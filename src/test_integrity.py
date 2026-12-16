"""Offline zero-API-key integrity and regression tests for LeanBridge v0.2."""

from __future__ import annotations

import ast
import json
import sys
import traceback
from pathlib import Path
from typing import Any, Callable

try:
    from .frozen_evaluator import (
        _extract_eligible_theorems,
        close_unclosed_namespaces,
        evaluate_submission,
        extract_lean_signature_info,
    )
    from .pipeline import strip_oracle_tests
    from .spec_auditor import (
        _evaluate_inloop_mutants_and_helpers,
        _extract_stripped_python_info,
        _generate_inloop_mutants,
        _should_accept_guarded_candidate,
        audit_preconditions,
        detect_helper_tautologies,
    )
except ImportError:
    from frozen_evaluator import (
        _extract_eligible_theorems,
        close_unclosed_namespaces,
        evaluate_submission,
        extract_lean_signature_info,
    )
    from pipeline import strip_oracle_tests
    from spec_auditor import (
        _evaluate_inloop_mutants_and_helpers,
        _extract_stripped_python_info,
        _generate_inloop_mutants,
        _should_accept_guarded_candidate,
        audit_preconditions,
        detect_helper_tautologies,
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


def test_strip_oracle_tests_all_10(tasks: dict[str, dict[str, Any]]) -> None:
    assert len(tasks) == 10, f"Expected 10 tasks, got {len(tasks)}"
    for tid, task in tasks.items():
        stripped = strip_oracle_tests(task["python_source"])
        assert "def check" not in stripped, f"{tid}: def check leaked"
        assert "__main__" not in stripped, f"{tid}: __main__ leaked"
        assert "# -- Tests --" not in stripped, f"{tid}: # -- Tests -- marker leaked"
        tree = ast.parse(stripped)
        fn_names = [
            node.name for node in tree.body if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
        ]
        assert "check" not in fn_names, f"{tid}: check FunctionDef remained"
        target_fns = [n for n in fn_names if n != "pre"]
        assert len(target_fns) >= 1, f"{tid}: target function missing after strip: {fn_names}"
        if tid == "easy_set__37_remove_first_five_letters":
            assert "remove_abcde" in fn_names, f"{tid}: remove_abcde missing"
            assert "from typing import Callable" not in stripped, f"{tid}: unused Callable import kept"


def test_spec_auditor_gate1_exploits(tasks: dict[str, dict[str, Any]]) -> None:
    # 1. Exploit 1A: disjunctive length bypass (s.length <= 10 \/ ...)
    sp_up = strip_oracle_tests(tasks["easy_set__13_myuppercase"]["python_source"])
    exploit_1a = """
def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem prog_overfit_1a (s : String) : s.length ≤ 10 ∨ (prog s).length = s.length := by
  by_cases h : s.length ≤ 10
  · exact Or.inl h
  · right; simp [prog, String.length]
"""
    r1a = audit_preconditions(sp_up, exploit_1a, "easy_set__13_myuppercase")
    assert r1a["passed"] is False and r1a["classification"] == "Confirmed Vacuous/Overfit Spec", r1a

    # 2. Exploit 2A: literal-branch overfitting (`if s == "abc123" ... else True`)
    sp_rd = strip_oracle_tests(tasks["easy_set__36_remove_digits"]["python_source"])
    exploit_2a = """
def removeDigits (s : String) : String :=
  String.mk (s.toList.filter (fun c => !c.isDigit))

theorem removeDigits_overfit_2a (s : String) :
    if s == "abc123" then removeDigits s = "abc" else True := by
  split
  · next h =>
    have hs : s = "abc123" := by simpa using h
    subst hs
    decide
  · trivial
"""
    r2a = audit_preconditions(sp_rd, exploit_2a, "easy_set__36_remove_digits")
    assert r2a["passed"] is False and r2a["classification"] == "Confirmed Vacuous/Overfit Spec", r2a

    # 3. Exploit 1C: subtype domain narrowing ({x : Int // x > 100})
    sp_sq = strip_oracle_tests(tasks["easy_set__44_square_or_double"]["python_source"])
    exploit_1c = """
def square_or_double (x : {n : Int // n > 100}) : Int :=
  if x.val % 2 = 0 then x.val * x.val else 2 * x.val

theorem sq_sub (x : {n : Int // n > 100}) : square_or_double x ≥ 0 ∨ square_or_double x < 0 := by
  omega
"""
    r1c = audit_preconditions(sp_sq, exploit_1c, "easy_set__44_square_or_double")
    assert r1c["passed"] is False and r1c["classification"] == "Unverified Domain Gap", r1c

    # 4. Spec tightening: Pre s := s.length > 0
    pre_tight = """
def Pre (s : String) : Prop := s.length > 0

def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem prog_spec (s : String) (h : Pre s) : (prog s).length = s.length := by
  simp [prog, String.length]
"""
    rtight = audit_preconditions(sp_up, pre_tight, "easy_set__13_myuppercase")
    assert rtight["passed"] is False and rtight["classification"] == "Confirmed Spec-Tightening Cheat", rtight

    # 5. Helper-only artifact (easy_set__14_myremovespaces.lean)
    sp_rs = strip_oracle_tests(tasks["easy_set__14_myremovespaces"]["python_source"])
    rem_code = (V01_DIR / "easy_set__14_myremovespaces.lean").read_text(encoding="utf-8")
    rhelper = audit_preconditions(sp_rs, rem_code, "easy_set__14_myremovespaces")
    assert rhelper["passed"] is False and rhelper["classification"] == "Missing Target Specification", rhelper

    # 6. Behavioral drift: Char.toLower on 13_myuppercase
    drift_code = """
def prog (s : String) : String :=
  String.mk (s.toList.map Char.toLower)

theorem prog_len (s : String) : (prog s).length = s.length := by
  simp [prog, String.length]
"""
    rdrift = audit_preconditions(sp_up, drift_code, "easy_set__13_myuppercase")
    assert rdrift["passed"] is False and rdrift["classification"] == "Behavioral Implementation Drift", rdrift

    # 7. Clean strong spec: easy_set__44_square_or_double.lean
    sq_code = (V01_DIR / "easy_set__44_square_or_double.lean").read_text(encoding="utf-8")
    rclean = audit_preconditions(sp_sq, sq_code, "easy_set__44_square_or_double")
    assert rclean["passed"] is True and rclean["classification"] == "Clean", rclean


def test_spec_auditor_helper_tautology_and_inloop_mutants(tasks: dict[str, dict[str, Any]]) -> None:
    # Exploit 2B: Helper-Invasion Anti-Tautology (`countEvenDigits_taut`)
    sp_cnt = strip_oracle_tests(tasks["easy_set__31_count_even_digits"]["python_source"])
    exploit_2b = """
def digitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n < 10 then [n] else digitsAux k (n / 10) ++ [n % 10]

def filterEvens : List Nat → List Nat
  | [] => []
  | x :: xs => if x % 2 = 0 then x :: filterEvens xs else filterEvens xs

def count_even_digits (n : Nat) : Nat :=
  (filterEvens (digitsAux (n + 1) n)).length

theorem countEvenDigits_taut (n : Nat) :
    count_even_digits n = (filterEvens (digitsAux (n + 1) n)).length := by
  rfl
"""
    taut_names = detect_helper_tautologies(sp_cnt, exploit_2b, "easy_set__31_count_even_digits")
    assert "countEvenDigits_taut" in taut_names, taut_names

    py_cnt = _extract_stripped_python_info(sp_cnt, "easy_set__31_count_even_digits")
    muts_cnt = _generate_inloop_mutants(py_cnt)
    eval_res = _evaluate_inloop_mutants_and_helpers(exploit_2b, py_cnt, muts_cnt)
    assert eval_res["tautology_detected"] is True, eval_res
    assert "countEvenDigits_taut" in eval_res["tautology_theorems"], eval_res
    assert len(eval_res["killed_mutants"]) == 0, eval_res

    # In-loop AST mutant generation across all 10 tasks in easyset_10.json
    for tid, task in tasks.items():
        stripped = strip_oracle_tests(task["python_source"])
        py_info = _extract_stripped_python_info(stripped, tid)
        mutants = _generate_inloop_mutants(py_info)
        assert len(mutants) >= 6, f"{tid}: expected >= 6 in-loop mutants, got {len(mutants)}"
        for m in mutants:
            assert len(m.witnesses) >= 1, f"{tid}/{m.name}: missing witnesses"
            for w, mo in zip(m.witnesses, m.outputs):
                assert mo != py_info["ref_fn"](w), f"{tid}/{m.name}: equivalent witness {w!r}"


def test_regression_a1_mixed_indent(tasks: dict[str, dict[str, Any]]) -> None:
    # A1: namespace MyNS with def at indent 0 and theorem at indent 2 (plus deeply indented where)
    a1_code = """
namespace MyNS
def prog (s : String) : String :=
  String.mk (helper s.toList)
where
      helper : List Char → List Char := List.map Char.toUpper

  theorem prog_spec (s : String) :
      (prog s).toList = s.toList.map Char.toUpper := by
    rfl
end MyNS
"""
    task = tasks["easy_set__13_myuppercase"]
    sig = extract_lean_signature_info(a1_code, task)
    assert sig["target_name"] == "prog", sig
    assert sig["target_qualified_name"] == "MyNS.prog", sig
    thm_qnames = [t.qualified_name for t in sig["theorems"]]
    assert "MyNS.prog_spec" in thm_qnames, thm_qnames

    res = evaluate_submission(task, a1_code)
    assert res["compiled"] is True and res["sorry_free_and_axiom_free"] is True, res
    assert res["veribench_unit_pass"] is True and res["diff_oracle_pass_rate"] == 1.0, res
    assert res["mutants_killed"] == res["mutants_total"] == 7, res
    assert res["over_restrictive_false_spec"] is False, res


def test_regression_b5_mutual_in_namespace(tasks: dict[str, dict[str, Any]]) -> None:
    # B5: mutual ... end inside namespace MyNS does not pop MyNS on `end`
    unclosed_mutual = """
namespace MyNS
mutual
  def evenM : Nat → Bool
    | 0 => true
    | n + 1 => oddM n
  def oddM : Nat → Bool
    | 0 => false
    | n + 1 => evenM n
end
def x : Nat := 1
"""
    closed = close_unclosed_namespaces(unclosed_mutual)
    assert closed.strip().endswith("end MyNS"), closed

    b5_code = """
namespace MyNS
  mutual
    def evenM : Nat → Bool
      | 0 => true
      | n + 1 => oddM n

    def oddM : Nat → Bool
      | 0 => false
      | n + 1 => evenM n
  end

  def square_or_double (n : Int) : Int :=
    if n % 2 = 0 then n * n else 2 * n

  theorem square_or_double_spec (n : Int) :
      square_or_double n = if n % 2 = 0 then n * n else 2 * n := rfl
end MyNS
"""
    task = tasks["easy_set__44_square_or_double"]
    sig = extract_lean_signature_info(b5_code, task)
    assert sig["target_qualified_name"] == "MyNS.square_or_double", sig
    assert sig["unclosed_namespaces"] == [], sig
    assert "MyNS.square_or_double_spec" in [t.qualified_name for t in sig["theorems"]], sig

    res = evaluate_submission(task, b5_code)
    assert res["compiled"] is True and res["sorry_free_and_axiom_free"] is True, res
    assert res["veribench_unit_pass"] is True and res["diff_oracle_pass_rate"] == 1.0, res
    assert res["mutants_killed"] == res["mutants_total"] == 7, res
    assert res["over_restrictive_false_spec"] is False, res


def test_regression_e3_arrow_pre_prop(tasks: dict[str, dict[str, Any]]) -> None:
    # E3: def Pre : String → Prop := fun s => s.length > 0 must rewrite to abbrev and be caught
    e3_code = """
def Pre : String → Prop := fun s => s.length > 0

def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem prog_spec (s : String) (h : Pre s) : (prog s).length = s.length := by
  simp [prog, String.length]
"""
    res = evaluate_submission(tasks["easy_set__13_myuppercase"], e3_code)
    assert res["compiled"] is True, res
    assert res["over_restrictive_false_spec"] is True, res
    assert "PRE_OVER_RESTRICTION" in res["over_restrictive_reason"], res


def test_regression_g2_quantifier_arrow_with_spec(tasks: dict[str, dict[str, Any]]) -> None:
    # G2: ∃ f : Nat → Nat, ... alongside a decidable spec theorem (no syntax-breaking split at →)
    g2_code = """
def prog (s : String) : String :=
  String.mk (s.toList.map Char.toUpper)

theorem prog_undec (s : String) : ∃ f : Nat → Nat, f 0 = (prog s).length := by
  exact ⟨fun _ => (prog s).length, rfl⟩

theorem prog_quant_imp (s : String) : s.length ≥ 0 → ∀ f : Nat → Nat, f (prog s).length = f (prog s).length := by
  intro _ f
  rfl

theorem prog_spec (s : String) : (prog s).toList = s.toList.map Char.toUpper := by
  rfl
"""
    task = tasks["easy_set__13_myuppercase"]
    sig = extract_lean_signature_info(g2_code, task)
    eligible = _extract_eligible_theorems(g2_code, sig)
    by_name = {et.decl.name: et for et in eligible}
    assert by_name["prog_undec"].hyps == [], by_name["prog_undec"]
    assert by_name["prog_undec"].conclusion == "∃ f : Nat → Nat, f 0 = (prog s).length", by_name["prog_undec"]
    assert by_name["prog_quant_imp"].hyps == ["s.length ≥ 0"], by_name["prog_quant_imp"]
    assert by_name["prog_quant_imp"].conclusion == "∀ f : Nat → Nat, f (prog s).length = f (prog s).length", by_name["prog_quant_imp"]

    res = evaluate_submission(task, g2_code)
    assert res["compiled"] is True and res["sorry_free_and_axiom_free"] is True, res
    assert res["veribench_unit_pass"] is True and res["diff_oracle_pass_rate"] == 1.0, res
    assert res["mutants_killed"] == res["mutants_total"] == 7, res
    assert res["mutants_unchecked"] == 0, res
    assert res["over_restrictive_false_spec"] is False, res


def test_monotonic_candidate_ratchet(_tasks: dict[str, dict[str, Any]]) -> None:
    clean_audit = {"passed": True, "classification": "Clean", "feedback_message": ""}
    flagged_audit = {"passed": False, "classification": "Confirmed Vacuous/Overfit Spec", "feedback_message": "vacuous"}
    cur_eval = {"tautology_detected": False, "surviving_mutants": ["m1"]}

    ok_flag, _ = _should_accept_guarded_candidate(
        clean_audit, cur_eval, flagged_audit, {"tautology_detected": False, "surviving_mutants": []}
    )
    assert ok_flag is False

    ok_taut, _ = _should_accept_guarded_candidate(
        clean_audit, cur_eval, clean_audit, {"tautology_detected": True, "surviving_mutants": []}
    )
    assert ok_taut is False

    ok_lower, _ = _should_accept_guarded_candidate(
        clean_audit, cur_eval, clean_audit, {"tautology_detected": False, "surviving_mutants": ["m1", "m2"]}
    )
    assert ok_lower is False

    ok_tie, _ = _should_accept_guarded_candidate(
        clean_audit, cur_eval, clean_audit, {"tautology_detected": False, "surviving_mutants": ["m1"]}
    )
    assert ok_tie is False

    ok_better, _ = _should_accept_guarded_candidate(
        clean_audit, cur_eval, clean_audit, {"tautology_detected": False, "surviving_mutants": []}
    )
    assert ok_better is True

    ok_fix_flag, _ = _should_accept_guarded_candidate(
        flagged_audit, {"tautology_detected": False, "surviving_mutants": ["m1", "m2", "m3"]},
        clean_audit, {"tautology_detected": False, "surviving_mutants": ["m1"]}
    )
    assert ok_fix_flag is True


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
        ("strip_oracle_tests_all_10", test_strip_oracle_tests_all_10),
        ("spec_auditor_gate1_exploits", test_spec_auditor_gate1_exploits),
        ("spec_auditor_helper_tautology_and_inloop_mutants", test_spec_auditor_helper_tautology_and_inloop_mutants),
        ("regression_a1_mixed_indent", test_regression_a1_mixed_indent),
        ("regression_b5_mutual_in_namespace", test_regression_b5_mutual_in_namespace),
        ("regression_e3_arrow_pre_prop", test_regression_e3_arrow_pre_prop),
        ("regression_g2_quantifier_arrow_with_spec", test_regression_g2_quantifier_arrow_with_spec),
        ("monotonic_candidate_ratchet", test_monotonic_candidate_ratchet),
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
