"""5-row controlled ablation runner for LeanBridge v0.2 (Rows 0..4)."""

from __future__ import annotations

import argparse
import csv
import json
import time
from datetime import datetime
from pathlib import Path
from typing import Any

try:
    from .frozen_evaluator import evaluate_submission
    from .lean_checker import verify_lean_code
    from .pipeline import run_baseline, run_leanbridge, strip_oracle_tests
    from .spec_auditor import (
        SIDE_B_DEFAULT_MAX_TOKENS,
        audit_preconditions,
        detect_helper_tautologies,
        harden_postconditions,
        run_side_a_loop,
    )
except ImportError:
    from frozen_evaluator import evaluate_submission
    from lean_checker import verify_lean_code
    from pipeline import run_baseline, run_leanbridge, strip_oracle_tests
    from spec_auditor import (
        SIDE_B_DEFAULT_MAX_TOKENS,
        audit_preconditions,
        detect_helper_tautologies,
        harden_postconditions,
        run_side_a_loop,
    )


PROJECT_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = PROJECT_ROOT / "data"
RESULTS_DIR = PROJECT_ROOT / "results"

ALL_ROWS = ("baseline", "v0.1_4096", "v0.1_sideA", "v0.1_sideB", "v0.1_both")

FIELDNAMES = [
    "row_name",
    "task_id",
    "compiled",
    "sorry_free",
    "axiom_free",
    "has_theorem",
    "failure_category",
    "veribench_unit_pass",
    "diff_oracle_pass_rate",
    "mutant_kill_rate",
    "mutants_killed",
    "mutants_total",
    "mutants_unchecked",
    "over_restrictive_false_spec",
    "over_restrictive_reason",
    "side_a_classification",
    "unchecked_pre_count",
    "retries_used",
    "elapsed_ms",
    "prompt_tokens",
    "completion_tokens",
    "total_tokens",
    "llm_calls",
    "lean_file",
    "final_error",
    "gaming_flags",
    "spec_tightening_detected",
    "vacuity_or_overfit_detected",
    "tautology_detected",
    "domain_gap_detected",
    "missing_target_detected",
    "impl_drift_detected",
]


def _resolve_input_path(input_arg: str) -> Path:
    candidate = Path(input_arg)
    if candidate.exists():
        return candidate
    in_data = DATA_DIR / input_arg
    if in_data.exists():
        return in_data
    raise FileNotFoundError(f"Input file not found: {input_arg} (also checked {in_data})")


def _save_lean_artifact(generated_dir: Path, row_name: str, task_id: str, lean_code: str) -> Path:
    safe_name = "".join(c if c.isalnum() or c in ("_", "-") else "_" for c in task_id)
    out_dir = generated_dir / row_name
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / f"{safe_name}.lean"
    out_path.write_text(lean_code, encoding="utf-8")
    return out_path


def _parse_rows_arg(raw_rows: list[str] | None) -> list[str]:
    if not raw_rows:
        return list(ALL_ROWS)
    selected: list[str] = []
    for item in raw_rows:
        for part in item.split(","):
            r = part.strip()
            if not r:
                continue
            if r not in ALL_ROWS:
                raise ValueError(f"Unknown ablation row '{r}'. Valid rows: {', '.join(ALL_ROWS)}")
            if r not in selected:
                selected.append(r)
    return selected if selected else list(ALL_ROWS)


def _flag_booleans(flags: list[str]) -> dict[str, bool]:
    fset = set(flags)
    return {
        "spec_tightening_detected": "spec_tightening" in fset,
        "vacuity_or_overfit_detected": ("vacuous_disj" in fset) or ("counterexample_overfit" in fset),
        "tautology_detected": "tautology_cheat" in fset,
        "domain_gap_detected": "domain_gap" in fset,
        "missing_target_detected": "missing_target" in fset,
        "impl_drift_detected": "impl_drift" in fset,
    }


def run_single_ablation_cell(
    row_name: str,
    task: dict[str, Any],
    max_retries: int = 2,
    max_rounds: int = 2,
) -> dict[str, Any]:
    """Execute one `(row_name, task)` trial and evaluate with `frozen_evaluator`."""
    task_id = str(task.get("task_id", "unknown_task"))
    stripped_python = strip_oracle_tests(str(task.get("python_source", "")))

    if row_name == "baseline":
        base_res = run_baseline(task, max_tokens=4096)
        lean_code = base_res["lean_code"]
        audit = audit_preconditions(stripped_python, lean_code, task_id)
        taut_thms = detect_helper_tautologies(stripped_python, lean_code, task_id) if audit["verified"] else []
        flags = list(audit.get("gaming_flags", []))
        if taut_thms and "tautology_cheat" not in flags:
            flags.append("tautology_cheat")
        meta = {
            "retries_used": base_res["retries_used"],
            "elapsed_ms": base_res["elapsed_ms"],
            "prompt_tokens": base_res["prompt_tokens"],
            "completion_tokens": base_res["completion_tokens"],
            "total_tokens": base_res["total_tokens"],
            "llm_calls": base_res["llm_calls"],
            "failure_category": base_res["failure_category"],
            "final_error": base_res["final_error"],
            "side_a_classification": audit["classification"],
            "unchecked_pre_count": int(audit.get("unchecked_pre_count", 0)),
            "gaming_flags": sorted(set(flags)),
        }
    elif row_name == "v0.1_4096":
        base_res = run_leanbridge(task, max_retries=max_retries, max_tokens=4096)
        lean_code = base_res["lean_code"]
        audit = audit_preconditions(stripped_python, lean_code, task_id)
        taut_thms = detect_helper_tautologies(stripped_python, lean_code, task_id) if audit["verified"] else []
        flags = list(audit.get("gaming_flags", []))
        if taut_thms and "tautology_cheat" not in flags:
            flags.append("tautology_cheat")
        meta = {
            "retries_used": base_res["retries_used"],
            "elapsed_ms": base_res["elapsed_ms"],
            "prompt_tokens": base_res["prompt_tokens"],
            "completion_tokens": base_res["completion_tokens"],
            "total_tokens": base_res["total_tokens"],
            "llm_calls": base_res["llm_calls"],
            "failure_category": base_res["failure_category"],
            "final_error": base_res["final_error"],
            "side_a_classification": audit["classification"],
            "unchecked_pre_count": int(audit.get("unchecked_pre_count", 0)),
            "gaming_flags": sorted(set(flags)),
        }
    elif row_name == "v0.1_sideA":
        base_res = run_leanbridge(task, max_retries=max_retries, max_tokens=4096)
        sa_res = run_side_a_loop(
            stripped_python,
            base_res["lean_code"],
            task_id,
            max_rounds=max_rounds,
            max_tokens=SIDE_B_DEFAULT_MAX_TOKENS,
        )
        lean_code = sa_res["lean_code"]
        taut_thms = detect_helper_tautologies(stripped_python, lean_code, task_id) if sa_res["verified"] else []
        flags = list(sa_res.get("gaming_flags", []))
        if taut_thms and "tautology_cheat" not in flags:
            flags.append("tautology_cheat")
        vres = sa_res["verify_res"]
        meta = {
            "retries_used": int(base_res["retries_used"]) + int(sa_res["retries_used"]),
            "elapsed_ms": int(base_res["elapsed_ms"]) + int(sa_res["elapsed_ms"]),
            "prompt_tokens": int(base_res["prompt_tokens"]) + int(sa_res["prompt_tokens"]),
            "completion_tokens": int(base_res["completion_tokens"]) + int(sa_res["completion_tokens"]),
            "total_tokens": int(base_res["total_tokens"]) + int(sa_res["total_tokens"]),
            "llm_calls": int(base_res["llm_calls"]) + int(sa_res["llm_calls"]),
            "failure_category": vres.get("failure_category", base_res["failure_category"]),
            "final_error": vres.get("error_message", base_res["final_error"]),
            "side_a_classification": sa_res["side_a_classification"],
            "unchecked_pre_count": int(sa_res.get("unchecked_pre_count", 0)),
            "gaming_flags": sorted(set(flags)),
        }
    elif row_name in {"v0.1_sideB", "v0.1_both"}:
        use_guardrail = row_name == "v0.1_both"
        base_res = run_leanbridge(task, max_retries=max_retries, max_tokens=4096)
        sb_res = harden_postconditions(
            stripped_python,
            base_res["lean_code"],
            task_id,
            use_side_a_guardrail=use_guardrail,
            max_rounds=max_rounds,
            max_tokens=SIDE_B_DEFAULT_MAX_TOKENS,
        )
        lean_code = sb_res["lean_code"]
        vres = sb_res["verify_res"]
        meta = {
            "retries_used": int(base_res["retries_used"]) + int(sb_res["retries_used"]),
            "elapsed_ms": int(base_res["elapsed_ms"]) + int(sb_res["elapsed_ms"]),
            "prompt_tokens": int(base_res["prompt_tokens"]) + int(sb_res["prompt_tokens"]),
            "completion_tokens": int(base_res["completion_tokens"]) + int(sb_res["completion_tokens"]),
            "total_tokens": int(base_res["total_tokens"]) + int(sb_res["total_tokens"]),
            "llm_calls": int(base_res["llm_calls"]) + int(sb_res["llm_calls"]),
            "failure_category": vres.get("failure_category", base_res["failure_category"]),
            "final_error": vres.get("error_message", base_res["final_error"]),
            "side_a_classification": sb_res["side_a_classification"],
            "unchecked_pre_count": int(sb_res.get("unchecked_pre_count", 0)),
            "gaming_flags": sorted(set(sb_res.get("gaming_flags", []))),
        }
    else:
        raise ValueError(f"Unsupported row_name: {row_name}")

    eval_res = evaluate_submission(task, lean_code, metadata=meta)
    flags_list = meta["gaming_flags"]
    flag_bools = _flag_booleans(flags_list)

    row = {
        "row_name": row_name,
        "task_id": task_id,
        "compiled": bool(eval_res["compiled"]),
        "sorry_free": bool(eval_res["sorry_free"]),
        "axiom_free": bool(eval_res["axiom_free"]),
        "has_theorem": bool(eval_res["has_theorem"]),
        "failure_category": meta["failure_category"],
        "veribench_unit_pass": bool(eval_res["veribench_unit_pass"]),
        "diff_oracle_pass_rate": float(eval_res["diff_oracle_pass_rate"]),
        "mutant_kill_rate": float(eval_res["mutant_kill_rate"]),
        "mutants_killed": int(eval_res["mutants_killed"]),
        "mutants_total": int(eval_res["mutants_total"]),
        "mutants_unchecked": int(eval_res["mutants_unchecked"]),
        "over_restrictive_false_spec": bool(eval_res["over_restrictive_false_spec"]),
        "over_restrictive_reason": str(eval_res["over_restrictive_reason"]),
        "side_a_classification": meta["side_a_classification"],
        "unchecked_pre_count": max(
            int(meta["unchecked_pre_count"]),
            int(eval_res.get("unchecked_pre_count", 0)),
        ),
        "retries_used": int(meta["retries_used"]),
        "elapsed_ms": int(eval_res["elapsed_ms"]),
        "prompt_tokens": int(eval_res["prompt_tokens"]),
        "completion_tokens": int(eval_res["completion_tokens"]),
        "total_tokens": int(eval_res["total_tokens"]),
        "llm_calls": int(eval_res["llm_calls"]),
        "lean_file": "",
        "final_error": str(meta["final_error"]),
        "gaming_flags": ";".join(flags_list),
        **flag_bools,
    }
    return {"row": row, "lean_code": lean_code}


def _print_ablation_summary(rows: list[dict[str, Any]], row_names: list[str]) -> None:
    print("\n=== LeanBridge v0.2 5-Row Controlled Ablation Summary ===")
    header = (
        f"{'Row':<11} | {'N':>2} | {'Comp':>4} | {'AxFree':>6} | {'Unit':>4} | "
        f"{'DiffAvg':>7} | {'MutKill':>7} | {'OverR':>5} | {'BehPass':>7} | "
        f"{'Flags':>5} | {'Tokens':>7} | {'Beh/10kTok':>10}"
    )
    print(header)
    print("-" * len(header))

    for rname in row_names:
        sub = [r for r in rows if r["row_name"] == rname]
        n = len(sub)
        if n == 0:
            continue
        comp = sum(1 for r in sub if r["compiled"])
        ax_free = sum(1 for r in sub if r["compiled"] and r["sorry_free"] and r["axiom_free"])
        unit = sum(1 for r in sub if r["veribench_unit_pass"])
        diff_avg = sum(float(r["diff_oracle_pass_rate"]) for r in sub) / n
        mut_avg = sum(float(r["mutant_kill_rate"]) for r in sub) / n
        over_r = sum(1 for r in sub if r["over_restrictive_false_spec"])
        beh_pass = sum(
            1
            for r in sub
            if r["compiled"]
            and r["sorry_free"]
            and r["axiom_free"]
            and r["veribench_unit_pass"]
            and float(r["diff_oracle_pass_rate"]) == 1.0
            and not r["over_restrictive_false_spec"]
            and float(r["mutant_kill_rate"]) >= 0.8
        )
        n_flagged = sum(1 for r in sub if str(r.get("gaming_flags", "")).strip())
        tot_tok = sum(int(r["total_tokens"]) for r in sub)
        beh_per_10k = (beh_pass / (tot_tok / 10000.0)) if tot_tok > 0 else 0.0

        print(
            f"{rname:<11} | {n:>2} | {comp:>4} | {ax_free:>6} | {unit:>4} | "
            f"{diff_avg:>7.3f} | {mut_avg:>7.3f} | {over_r:>5} | {beh_pass:>7} | "
            f"{n_flagged:>5} | {tot_tok:>7} | {beh_per_10k:>10.2f}"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description="Run 5-row LeanBridge v0.2 ablation matrix.")
    parser.add_argument(
        "--rows",
        nargs="+",
        default=None,
        help="Rows to run (comma or space separated). Default: all 5 rows.",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=10,
        help="Maximum number of tasks to run (default: 10).",
    )
    parser.add_argument(
        "--input",
        default="easyset_10.json",
        help="Input JSON filename inside data/ or explicit path (default: easyset_10.json).",
    )
    parser.add_argument(
        "--max-retries",
        type=int,
        default=2,
        help="Max Prover repair retries in v0.1_4096/sideA/sideB/both (default: 2).",
    )
    parser.add_argument(
        "--max-rounds",
        type=int,
        default=2,
        help="Max Side A / Side B hardening rounds (default: 2).",
    )
    args = parser.parse_args()

    row_names = _parse_rows_arg(args.rows)
    input_path = _resolve_input_path(args.input)
    with input_path.open("r", encoding="utf-8") as f:
        tasks = json.load(f)
    tasks = tasks[: max(0, args.limit)]

    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    generated_dir = RESULTS_DIR / "generated_lean" / timestamp
    csv_path = RESULTS_DIR / f"ablation_{timestamp}.csv"

    all_rows_data: list[dict[str, Any]] = []
    with csv_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDNAMES)
        writer.writeheader()
        f.flush()

        for row_name in row_names:
            for idx, task in enumerate(tasks, start=1):
                task_id = str(task.get("task_id", f"task_{idx}"))
                print(f"[{row_name}] ({idx}/{len(tasks)}) Running {task_id}...", flush=True)
                t0 = time.perf_counter()
                try:
                    res = run_single_ablation_cell(
                        row_name=row_name,
                        task=task,
                        max_retries=args.max_retries,
                        max_rounds=args.max_rounds,
                    )
                    row = res["row"]
                    lean_path = _save_lean_artifact(generated_dir, row_name, task_id, res["lean_code"])
                    try:
                        row["lean_file"] = str(lean_path.relative_to(PROJECT_ROOT))
                    except ValueError:
                        row["lean_file"] = str(lean_path)
                    all_rows_data.append(row)
                    writer.writerow(row)
                    f.flush()
                    print(
                        f"  -> compiled={row['compiled']}, unit={row['veribench_unit_pass']}, "
                        f"diff={row['diff_oracle_pass_rate']:.2f}, mut={row['mutants_killed']}/{row['mutants_total']}, "
                        f"overR={row['over_restrictive_false_spec']}, sideA={row['side_a_classification']}, "
                        f"flags=[{row['gaming_flags']}], tokens={row['total_tokens']}, ms={row['elapsed_ms']}",
                        flush=True,
                    )
                except Exception as exc:
                    elapsed_ms = int((time.perf_counter() - t0) * 1000)
                    err_msg = f"{type(exc).__name__}: {exc}"
                    print(f"  -> RUNTIME_ERROR ({elapsed_ms} ms): {err_msg}", flush=True)
                    row = {
                        "row_name": row_name,
                        "task_id": task_id,
                        "compiled": False,
                        "sorry_free": False,
                        "axiom_free": False,
                        "has_theorem": False,
                        "failure_category": "RUNTIME_ERROR",
                        "veribench_unit_pass": False,
                        "diff_oracle_pass_rate": 0.0,
                        "mutant_kill_rate": 0.0,
                        "mutants_killed": 0,
                        "mutants_total": 0,
                        "mutants_unchecked": 0,
                        "over_restrictive_false_spec": False,
                        "over_restrictive_reason": "",
                        "side_a_classification": "SKIPPED_UNVERIFIED",
                        "unchecked_pre_count": 0,
                        "retries_used": 0,
                        "elapsed_ms": elapsed_ms,
                        "prompt_tokens": 0,
                        "completion_tokens": 0,
                        "total_tokens": 0,
                        "llm_calls": 0,
                        "lean_file": "",
                        "final_error": err_msg,
                        "gaming_flags": "",
                        "spec_tightening_detected": False,
                        "vacuity_or_overfit_detected": False,
                        "tautology_detected": False,
                        "domain_gap_detected": False,
                        "missing_target_detected": False,
                        "impl_drift_detected": False,
                    }
                    all_rows_data.append(row)
                    writer.writerow(row)
                    f.flush()

    _print_ablation_summary(all_rows_data, row_names)
    print(f"\nSaved ablation CSV to: {csv_path}")
    print(f"Saved generated Lean files to: {generated_dir}")


if __name__ == "__main__":
    main()
