"""CLI benchmark runner comparing baseline vs LeanBridge on VeriBench tasks."""

from __future__ import annotations

import argparse
import csv
import json
import time
from collections import Counter
from datetime import datetime
from pathlib import Path
from typing import Any

try:
    from .pipeline import run_task
except ImportError:
    from pipeline import run_task

PROJECT_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = PROJECT_ROOT / "data"
RESULTS_DIR = PROJECT_ROOT / "results"


def _resolve_input_path(input_arg: str) -> Path:
    """Resolve input JSON path directly or inside data/."""
    candidate = Path(input_arg)
    if candidate.exists():
        return candidate
    in_data = DATA_DIR / input_arg
    if in_data.exists():
        return in_data
    raise FileNotFoundError(f"Input file not found: {input_arg} (also checked {in_data})")


def _save_lean_artifact(
    generated_dir: Path,
    mode: str,
    task_id: str,
    lean_code: str,
) -> Path:
    """Persist generated Lean file for inspection under results/generated_lean/."""
    safe_name = "".join(c if c.isalnum() or c in ("_", "-") else "_" for c in task_id)
    out_dir = generated_dir / mode
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / f"{safe_name}.lean"
    out_path.write_text(lean_code, encoding="utf-8")
    return out_path


def _print_comparison_table(results: list[dict[str, Any]], modes: list[str]) -> None:
    """Print a grounded Before vs After summary table from real execution results."""
    print("\n=== VeriBench Benchmark Summary ===")
    header = (
        f"{'Mode':<12} | {'Tasks':>5} | {'Compiled':>12} | {'Sorry-Free':>12} | "
        f"{'Has-Thm':>11} | {'Verified':>12} | {'Retries':>7} | {'Avg ms':>8}"
    )
    print(header)
    print("-" * len(header))

    for mode in modes:
        rows = [r for r in results if r["mode"] == mode]
        total = len(rows)
        if total == 0:
            continue
        compiled = sum(1 for r in rows if r["compiled"])
        sorry_free = sum(1 for r in rows if r["sorry_free"])
        has_thm = sum(1 for r in rows if r["has_theorem"])
        verified = sum(1 for r in rows if r["verified"])
        retries = sum(int(r["retries_used"]) for r in rows)
        avg_ms = sum(int(r["elapsed_ms"]) for r in rows) // total

        print(
            f"{mode:<12} | {total:>5} | "
            f"{compiled:>3}/{total:<2} ({100*compiled/total:5.1f}%) | "
            f"{sorry_free:>3}/{total:<2} ({100*sorry_free/total:5.1f}%) | "
            f"{has_thm:>2}/{total:<2} ({100*has_thm/total:5.1f}%) | "
            f"{verified:>3}/{total:<2} ({100*verified/total:5.1f}%) | "
            f"{retries:>7} | {avg_ms:>8}"
        )


def _print_failure_breakdown(results: list[dict[str, Any]], modes: list[str]) -> None:
    """Print exact per-category counts for baseline vs leanbridge."""
    print("\n=== Failure Root-Cause Breakdown ===")
    categories = sorted(
        {str(r.get("failure_category", "UNKNOWN")) for r in results}
    )
    header = f"{'Category':<24} | " + " | ".join(f"{m:>10}" for m in modes)
    print(header)
    print("-" * len(header))
    for cat in categories:
        counts = []
        for m in modes:
            c = Counter(
                str(r.get("failure_category", "UNKNOWN"))
                for r in results
                if r["mode"] == m
            )[cat]
            counts.append(f"{c:>10}")
        print(f"{cat:<24} | " + " | ".join(counts))


def main() -> None:
    parser = argparse.ArgumentParser(description="Run VeriBench Python-to-Lean 4 benchmark.")
    parser.add_argument(
        "--mode",
        choices=["baseline", "leanbridge", "both"],
        default="both",
        help="Verification mode to run (default: both).",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=10,
        help="Maximum number of tasks to evaluate (default: 10).",
    )
    parser.add_argument(
        "--input",
        default="easyset_10.json",
        help="Input JSON filename inside data/ or explicit path (default: easyset_10.json).",
    )
    args = parser.parse_args()

    input_path = _resolve_input_path(args.input)
    with input_path.open("r", encoding="utf-8") as f:
        tasks = json.load(f)
    tasks = tasks[: max(0, args.limit)]

    modes = ["baseline", "leanbridge"] if args.mode == "both" else [args.mode]
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    generated_dir = RESULTS_DIR / "generated_lean" / timestamp
    csv_path = RESULTS_DIR / f"benchmark_{timestamp}.csv"

    all_results: list[dict[str, Any]] = []
    fieldnames = [
        "task_id",
        "mode",
        "verified",
        "compiled",
        "sorry_free",
        "axiom_free",
        "has_theorem",
        "failure_category",
        "retries_used",
        "elapsed_ms",
        "prompt_tokens",
        "completion_tokens",
        "total_tokens",
        "llm_calls",
        "first_error",
        "final_error",
        "lean_file",
    ]

    with csv_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        f.flush()

        for mode in modes:
            for idx, task in enumerate(tasks, start=1):
                task_id = str(task.get("task_id", f"task_{idx}"))
                print(f"[{mode}] ({idx}/{len(tasks)}) Running {task_id}...", flush=True)
                task_start = time.perf_counter()
                try:
                    res = run_task(task, mode)
                    lean_file = _save_lean_artifact(generated_dir, mode, task_id, res["lean_code"])
                    row = {k: res[k] for k in fieldnames if k != "lean_file"}
                    try:
                        row["lean_file"] = str(lean_file.relative_to(PROJECT_ROOT))
                    except ValueError:
                        row["lean_file"] = str(lean_file)
                    all_results.append(row)
                    writer.writerow(row)
                    f.flush()
                    status = "VERIFIED" if res["verified"] else "FAILED"
                    print(
                        f"  -> {status} [{res['failure_category']}] (compiled={res['compiled']}, sorry_free={res['sorry_free']}, "
                        f"axiom_free={res['axiom_free']}, has_theorem={res['has_theorem']}, retries={res['retries_used']}, "
                        f"tokens={res['total_tokens']}, elapsed_ms={res['elapsed_ms']})",
                        flush=True,
                    )
                except Exception as exc:
                    elapsed_ms = int((time.perf_counter() - task_start) * 1000)
                    err_msg = f"{type(exc).__name__}: {exc}"
                    print(f"  -> ERROR ({elapsed_ms} ms): {err_msg}", flush=True)
                    row = {
                        "task_id": task_id,
                        "mode": mode,
                        "verified": False,
                        "compiled": False,
                        "sorry_free": False,
                        "axiom_free": False,
                        "has_theorem": False,
                        "failure_category": "RUNTIME_ERROR",
                        "retries_used": 0,
                        "elapsed_ms": elapsed_ms,
                        "prompt_tokens": 0,
                        "completion_tokens": 0,
                        "total_tokens": 0,
                        "llm_calls": 0,
                        "first_error": err_msg,
                        "final_error": err_msg,
                        "lean_file": "",
                    }
                    all_results.append(row)
                    writer.writerow(row)
                    f.flush()

    _print_comparison_table(all_results, modes)
    _print_failure_breakdown(all_results, modes)
    print(f"\nSaved CSV results to: {csv_path}")
    print(f"Saved generated Lean files to: {generated_dir}")


if __name__ == "__main__":
    main()
