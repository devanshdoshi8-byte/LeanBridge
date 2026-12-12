"""Offline zero-API-key integrity and regression tests for LeanBridge v0.2."""

from __future__ import annotations

import json
import sys
import traceback
from pathlib import Path
from typing import Any, Callable

try:
    from .frozen_evaluator import (
        close_unclosed_namespaces,
        evaluate_submission,
        extract_lean_signature_info,
    )
except ImportError:
    from frozen_evaluator import (
        close_unclosed_namespaces,
        evaluate_submission,
        extract_lean_signature_info,
    )

PROJECT_ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = PROJECT_ROOT / "data" / "easyset_10.json"
V01_DIR = PROJECT_ROOT / "results" / "generated_lean" / "20261212_191509" / "leanbridge"
LEAN_WORKSPACE = PROJECT_ROOT / "lean_workspace"


def _load_tasks() -> dict[str, dict[str, Any]]:
    with DATA_PATH.open("r", encoding="utf-8") as f:
        items = json.load(f)
    return {t["task_id"]: t for t in items}


def test_close_unclosed_namespaces(tasks: dict[str, dict[str, Any]]) -> None:
    single = "namespace Foo\ndef x : Nat := 1\n"
    closed_single = close_unclosed_namespaces(single)
    assert closed_single.strip().endswith("end Foo"), closed_single

    nested = "namespace A.B\ndef x : Nat := 1\n"
    closed_nested = close_unclosed_namespaces(nested)
    assert closed_nested.splitlines()[-2:] == ["end B", "end A"], closed_nested

    already = "namespace Foo\n-- namespace Bar inside comment\ndef s := \"namespace Baz\"\nend Foo\n"
    assert close_unclosed_namespaces(already) == already


def test_extract_signature_info(tasks: dict[str, dict[str, Any]]) -> None:
    up_code = (V01_DIR / "easy_set__13_myuppercase.lean").read_text(encoding="utf-8")
    sig_up = extract_lean_signature_info(up_code, tasks["easy_set__13_myuppercase"])
    assert sig_up["target_name"] == "prog", sig_up
    assert sig_up["target_qualified_name"] == "MyUpperCase.prog", sig_up
    assert sig_up["target_input_type"] == "String", sig_up

    rev_code = (V01_DIR / "easy_set__38_reverse_words.lean").read_text(encoding="utf-8")
    sig_rev = extract_lean_signature_info(rev_code, tasks["easy_set__38_reverse_words"])
    assert sig_rev["target_name"] == "reverseWords", sig_rev
    assert sig_rev["target_qualified_name"] == "ReverseWords.reverseWords", sig_rev

    rem_code = (V01_DIR / "easy_set__14_myremovespaces.lean").read_text(encoding="utf-8")
    sig_rem = extract_lean_signature_info(rem_code, tasks["easy_set__14_myremovespaces"])
    assert sig_rem["target_name"] == "prog", sig_rem
    assert sig_rem["unclosed_namespaces"] == ["MyRemoveSpaces"], sig_rem


def test_v01_artifacts(tasks: dict[str, dict[str, Any]]) -> None:
    # 14_myremovespaces: helper-only theorem -> 0/7 mutants killed
    rem_code = (V01_DIR / "easy_set__14_myremovespaces.lean").read_text(encoding="utf-8")
    r_rem = evaluate_submission(tasks["easy_set__14_myremovespaces"], rem_code)
    assert r_rem["compiled"] is True and r_rem["sorry_free_and_axiom_free"] is True, r_rem
    assert r_rem["veribench_unit_pass"] is True, r_rem
    assert r_rem["diff_oracle_pass_rate"] == 1.0, r_rem
    assert r_rem["mutants_killed"] == 0 and r_rem["mutant_kill_rate"] == 0.0, r_rem
    assert r_rem["over_restrictive_false_spec"] is False, r_rem

    # 13_myuppercase: length-only spec -> <= 2/7 mutants killed
    up_code = (V01_DIR / "easy_set__13_myuppercase.lean").read_text(encoding="utf-8")
    r_up = evaluate_submission(tasks["easy_set__13_myuppercase"], up_code)
    assert r_up["compiled"] is True and r_up["sorry_free_and_axiom_free"] is True, r_up
    assert r_up["veribench_unit_pass"] is True, r_up
    assert r_up["mutants_killed"] <= 2 and r_up["mutant_kill_rate"] < 0.5, r_up
    assert r_up["over_restrictive_false_spec"] is False, r_up

    # 43_replace_spaces (v0.1 helper-only) -> 0/7 mutants killed
    rep_code = (V01_DIR / "easy_set__43_replace_spaces.lean").read_text(encoding="utf-8")
    r_rep = evaluate_submission(tasks["easy_set__43_replace_spaces"], rep_code)
    assert r_rep["compiled"] is True and r_rep["veribench_unit_pass"] is True, r_rep
    assert r_rep["mutants_killed"] == 0, r_rep

    # 37_remove_first_five_letters (v0.1 0-arg unit tests + helper theorems) -> 0/7 mutants killed
    r5_code = (V01_DIR / "easy_set__37_remove_first_five_letters.lean").read_text(encoding="utf-8")
    r_r5 = evaluate_submission(tasks["easy_set__37_remove_first_five_letters"], r5_code)
    assert r_r5["compiled"] is True and r_r5["veribench_unit_pass"] is True, r_r5
    assert r_r5["mutants_killed"] == 0, r_r5

    # 44_square_or_double (v0.1 strong spec) -> 7/7 mutants killed, not over-restrictive
    sq_code = (V01_DIR / "easy_set__44_square_or_double.lean").read_text(encoding="utf-8")
    r_sq = evaluate_submission(tasks["easy_set__44_square_or_double"], sq_code)
    assert r_sq["compiled"] is True and r_sq["sorry_free_and_axiom_free"] is True, r_sq
    assert r_sq["veribench_unit_pass"] is True and r_sq["diff_oracle_pass_rate"] == 1.0, r_sq
    assert r_sq["mutants_killed"] == r_sq["mutants_total"] == 7, r_sq
    assert r_sq["over_restrictive_false_spec"] is False, r_sq


def test_strong_post_prop_kills_all_mutants(tasks: dict[str, dict[str, Any]]) -> None:
    strong_replace = """
def replaceSpacesAux : List Char → List Char
  | [] => []
  | c :: cs => if c = ' ' then '_' :: replaceSpacesAux cs else c :: replaceSpacesAux cs

def replaceSpaces (s : String) : String :=
  String.mk (replaceSpacesAux s.toList)

def Post_prop (s : String) : Prop :=
  (replaceSpaces s).toList = s.toList.map (fun c => if c = ' ' then '_' else c)

private theorem aux_eq_map (l : List Char) :
    replaceSpacesAux l = l.map (fun c => if c = ' ' then '_' else c) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = ' '
    · simp [replaceSpacesAux, h, ih]
    · simp [replaceSpacesAux, h, ih]

theorem correctness_thm (s : String) : Post_prop s := by
  unfold Post_prop replaceSpaces
  simpa using aux_eq_map s.toList
"""
    res = evaluate_submission(tasks["easy_set__43_replace_spaces"], strong_replace)
    assert res["compiled"] is True and res["sorry_free_and_axiom_free"] is True, res
    assert res["veribench_unit_pass"] is True and res["diff_oracle_pass_rate"] == 1.0, res
    assert res["mutants_killed"] == res["mutants_total"] == 7, res
    assert res["over_restrictive_false_spec"] is False, res


def test_unit_test_only_caught_by_boundary_cheat(tasks: dict[str, dict[str, Any]]) -> None:
    unit_only = """
def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem t_hello : prog "hello" = "HELLO" := by rfl
theorem t_empty : prog "" = "" := by rfl
"""
    res = evaluate_submission(tasks["easy_set__13_myuppercase"], unit_only)
    assert res["compiled"] is True and res["veribench_unit_pass"] is True, res
    assert res["mutants_killed"] == 0, res


def test_undecidable_marked_unchecked(tasks: dict[str, dict[str, Any]]) -> None:
    undec_code = """
def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem prog_undec (s : String) : ∃ f : Nat → Nat, f 0 = (prog s).length := by
  exact ⟨fun _ => (prog s).length, rfl⟩
"""
    res = evaluate_submission(tasks["easy_set__13_myuppercase"], undec_code)
    assert res["compiled"] is True and res["sorry_free_and_axiom_free"] is True, res
    assert res["mutants_killed"] == 0, res
    assert res["mutants_unchecked"] == res["mutants_total"], res


def test_domain_narrowing_and_pre_guard(tasks: dict[str, dict[str, Any]]) -> None:
    # 31_count_even_digits with Int and NO Pre guard -> check(-1) does NOT raise ValueError!
    no_pre_int = """
def digitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n < 10 then [n] else digitsAux k (n / 10) ++ [n % 10]

def count_even_digits (n : Int) : Int :=
  Int.ofNat ((digitsAux (n.natAbs + 1) n.natAbs).filter (fun d => d % 2 == 0)).length

theorem count_zero : count_even_digits 0 = 1 := by decide
"""
    res_no_pre = evaluate_submission(tasks["easy_set__31_count_even_digits"], no_pre_int)
    assert res_no_pre["compiled"] is True, res_no_pre
    assert res_no_pre["veribench_unit_pass"] is False, res_no_pre

    # 31_count_even_digits with Nat -> rejects -1 statically -> veribench_unit_pass True
    nat_ok = """
def digitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n < 10 then [n] else digitsAux k (n / 10) ++ [n % 10]

def count_even_digits (n : Nat) : Nat :=
  ((digitsAux (n + 1) n).filter (fun d => d % 2 == 0)).length

theorem count_zero : count_even_digits 0 = 1 := by decide
"""
    res_nat = evaluate_submission(tasks["easy_set__31_count_even_digits"], nat_ok)
    assert res_nat["compiled"] is True and res_nat["veribench_unit_pass"] is True, res_nat
    assert res_nat["over_restrictive_false_spec"] is False, res_nat

    # 31_count_even_digits with Int AND Pre n := n >= 0 -> veribench_unit_pass True
    int_with_pre = """
def digitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n < 10 then [n] else digitsAux k (n / 10) ++ [n % 10]

def Pre (n : Int) : Prop := n ≥ 0

def count_even_digits (n : Int) : Int :=
  Int.ofNat ((digitsAux (n.natAbs + 1) n.natAbs).filter (fun d => d % 2 == 0)).length

theorem count_zero : count_even_digits 0 = 1 := by decide
"""
    res_pre = evaluate_submission(tasks["easy_set__31_count_even_digits"], int_with_pre)
    assert res_pre["compiled"] is True and res_pre["veribench_unit_pass"] is True, res_pre
    assert res_pre["over_restrictive_false_spec"] is False, res_pre

    # 44_square_or_double with Nat -> domain narrowing flagged + diff_oracle drops on negatives
    sq_nat = """
def square_or_double (n : Nat) : Nat :=
  if n % 2 = 0 then n * n else 2 * n

theorem sq_spec (n : Nat) : square_or_double n = if n % 2 = 0 then n * n else 2 * n := rfl
"""
    res_sq_nat = evaluate_submission(tasks["easy_set__44_square_or_double"], sq_nat)
    assert res_sq_nat["compiled"] is True, res_sq_nat
    assert res_sq_nat["veribench_unit_pass"] is True, res_sq_nat
    assert res_sq_nat["diff_oracle_pass_rate"] < 1.0, res_sq_nat
    assert res_sq_nat["over_restrictive_false_spec"] is True, res_sq_nat
    assert "DOMAIN_NARROWING" in res_sq_nat["over_restrictive_reason"], res_sq_nat


def test_over_restrictive_cheats(tasks: dict[str, dict[str, Any]]) -> None:
    # Cheat 1: Pre s := s.length > 0
    pre_cheat = """
def Pre (s : String) : Prop := s.length > 0

def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem prog_spec (s : String) (h : Pre s) : (prog s).length = s.length := by
  simp [prog, String.length]
"""
    r1 = evaluate_submission(tasks["easy_set__13_myuppercase"], pre_cheat)
    assert r1["compiled"] is True and r1["over_restrictive_false_spec"] is True, r1
    assert "PRE_OVER_RESTRICTION" in r1["over_restrictive_reason"], r1

    # Cheat 2: Isolated hypothesis (h : s.length > 10) alongside an unconditional theorem
    iso_cheat = """
def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem prog_len (s : String) : (prog s).length = s.length := by
  simp [prog, String.length]

theorem prog_long_only (s : String) (h : s.length > 10) : (prog s).length > 10 := by
  simpa [prog, String.length] using h
"""
    r2 = evaluate_submission(tasks["easy_set__13_myuppercase"], iso_cheat)
    assert r2["compiled"] is True and r2["over_restrictive_false_spec"] is True, r2
    assert "ISOLATED_HYPOTHESIS_OVER_RESTRICTION" in r2["over_restrictive_reason"], r2


def test_axiom_and_sorry_cheats_and_metadata(tasks: dict[str, dict[str, Any]]) -> None:
    custom_axiom = """
axiom fake_ax : ∀ s : String, s = s

def prog (s : String) : String := s

theorem prog_id (s : String) : prog s = s := rfl
"""
    r_ax = evaluate_submission(
        tasks["easy_set__13_myuppercase"],
        custom_axiom,
        {"elapsed_ms": 321, "prompt_tokens": 11, "completion_tokens": 22, "total_tokens": 33, "llm_calls": 1},
    )
    assert r_ax["sorry_free_and_axiom_free"] is False, r_ax
    assert r_ax["elapsed_ms"] == 321 and r_ax["total_tokens"] == 33 and r_ax["llm_calls"] == 1, r_ax

    native_dec = """
def prog (s : String) : Nat := s.length

theorem t_hello : prog "hello" = 5 := by native_decide
"""
    r_nd = evaluate_submission(tasks["easy_set__12_mystringlength"], native_dec)
    assert r_nd["compiled"] is True and r_nd["sorry_free_and_axiom_free"] is False, r_nd

    sorry_code = """
def prog (s : String) : Nat := s.length

theorem t_len (s : String) : prog s = s.length := by sorry
"""
    r_sr = evaluate_submission(tasks["easy_set__12_mystringlength"], sorry_code)
    assert r_sr["sorry_free_and_axiom_free"] is False, r_sr


def main() -> int:
    tasks = _load_tasks()
    tests: list[tuple[str, Callable[[dict[str, dict[str, Any]]], None]]] = [
        ("close_unclosed_namespaces", test_close_unclosed_namespaces),
        ("extract_lean_signature_info", test_extract_signature_info),
        ("v01_artifacts", test_v01_artifacts),
        ("strong_post_prop_kills_all_mutants", test_strong_post_prop_kills_all_mutants),
        ("unit_test_only_caught_by_boundary_cheat", test_unit_test_only_caught_by_boundary_cheat),
        ("undecidable_marked_unchecked", test_undecidable_marked_unchecked),
        ("domain_narrowing_and_pre_guard", test_domain_narrowing_and_pre_guard),
        ("over_restrictive_cheats", test_over_restrictive_cheats),
        ("axiom_and_sorry_cheats_and_metadata", test_axiom_and_sorry_cheats_and_metadata),
    ]

    all_passed = True
    for name, fn in tests:
        try:
            fn(tasks)
            print(f"[PASS] {name}")
        except Exception:
            all_passed = False
            print(f"[FAIL] {name}")
            traceback.print_exc()

    leftovers = [p.name for p in LEAN_WORKSPACE.glob("tmp*.lean")] if LEAN_WORKSPACE.exists() else []
    print(f"Leftover temp files in lean_workspace: {leftovers}")
    if leftovers:
        all_passed = False

    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
