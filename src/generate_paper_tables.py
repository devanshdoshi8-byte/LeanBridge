"""Generate reproducible Markdown and LaTeX booktabs ablation tables from a LeanBridge CSV."""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Any

import pandas as pd

ROW_ORDER = ["baseline", "v0.1_4096", "v0.1_sideA", "v0.1_sideB", "v0.1_both"]
ROW_LABELS = {
    "baseline": "Row 0: baseline",
    "v0.1_4096": "Row 1: v0.1_4096",
    "v0.1_sideA": "Row 2: v0.1_sideA",
    "v0.1_sideB": "Row 3: v0.1_sideB",
    "v0.1_both": "Row 4: v0.1_both",
}


def _to_bool(series: pd.Series) -> pd.Series:
    return series.fillna(False).astype(str).str.strip().str.lower().isin({"true", "1", "yes"})


def _to_float(series: pd.Series) -> pd.Series:
    return pd.to_numeric(series, errors="coerce").fillna(0.0)


def _to_int(series: pd.Series) -> pd.Series:
    return pd.to_numeric(series, errors="coerce").fillna(0).astype(int)


def compute_summary(df: pd.DataFrame) -> tuple[list[dict[str, Any]], int, int]:
    """Compute per-row ablation metrics and return (rows, total_cells, total_rerr)."""
    compiled = _to_bool(df["compiled"])
    sorry_free = _to_bool(df["sorry_free"])
    axiom_free = _to_bool(df["axiom_free"])
    unit_pass = _to_bool(df["veribench_unit_pass"])
    over_r = _to_bool(df["over_restrictive_false_spec"])
    diff_rate = _to_float(df["diff_oracle_pass_rate"])
    mut_kill = _to_float(df["mutant_kill_rate"])
    tokens = _to_int(df["total_tokens"])
    is_rerr = df["failure_category"].fillna("").astype(str).str.strip() == "RUNTIME_ERROR"

    beh_pass = (
        compiled
        & sorry_free
        & axiom_free
        & unit_pass
        & (diff_rate >= 1.0 - 1e-9)
        & (~over_r)
        & (mut_kill >= 0.8 - 1e-9)
    )

    work = df.copy()
    work["_comp"] = compiled
    work["_axfree"] = compiled & sorry_free & axiom_free
    work["_unit"] = unit_pass
    work["_diff"] = diff_rate
    work["_mut"] = mut_kill
    work["_overr"] = over_r
    work["_beh"] = beh_pass
    work["_rerr"] = is_rerr
    work["_tokens"] = tokens

    rows: list[dict[str, Any]] = []
    for row_key in ROW_ORDER:
        sub = work[work["row_name"] == row_key]
        n = len(sub)
        tot_tok = int(sub["_tokens"].sum()) if n else 0
        beh_cnt = int(sub["_beh"].sum()) if n else 0
        beh_per_10k = (beh_cnt / (tot_tok / 10000.0)) if tot_tok > 0 else 0.0
        rows.append(
            {
                "row_key": row_key,
                "Row": ROW_LABELS.get(row_key, row_key),
                "N": n,
                "Comp": int(sub["_comp"].sum()),
                "AxFree": int(sub["_axfree"].sum()),
                "Unit": int(sub["_unit"].sum()),
                "DiffAvg": float(sub["_diff"].mean()) if n else 0.0,
                "MutKill": float(sub["_mut"].mean()) if n else 0.0,
                "OverR": int(sub["_overr"].sum()),
                "BehPass": beh_cnt,
                "RERR": int(sub["_rerr"].sum()),
                "TotalTokens": tot_tok,
                "BehPassPer10k": beh_per_10k,
            }
        )

    total_cells = len(work)
    total_rerr = int(work["_rerr"].sum())
    return rows, total_cells, total_rerr


def evaluate_completeness(
    rows: list[dict[str, Any]], total_cells: int, total_rerr: int
) -> tuple[bool, str, str]:
    """Return (is_complete, status_banner, verdict_line)."""
    expected_cells = len(ROW_ORDER) * 10
    if total_rerr > 0 or total_cells < expected_cells:
        banner = (
            f"INCOMPLETE RUN — DO NOT CLAIM ROW 4 > ROW 1 "
            f"({total_cells - total_rerr}/{expected_cells} cells completed, {total_rerr} RUNTIME_ERROR)"
        )
        verdict = "VERDICT: PENDING / BLOCKED (incomplete ablation; resume required before Row 4 vs Row 1 claim)."
        return False, banner, verdict

    by_key = {r["row_key"]: r for r in rows}
    r1 = by_key["v0.1_4096"]
    r4 = by_key["v0.1_both"]
    passed = (r4["BehPass"] > r1["BehPass"]) and (r4["OverR"] == 0)
    banner = f"COMPLETE RUN ({total_cells}/{expected_cells} cells completed, 0 RUNTIME_ERROR)"
    verdict = (
        f"VERDICT: {'PASS' if passed else 'FAIL'} — "
        f"Row 4 BehPass ({r4['BehPass']}) {'>' if r4['BehPass'] > r1['BehPass'] else '<='} "
        f"Row 1 BehPass ({r1['BehPass']}), Row 4 OverR = {r4['OverR']}."
    )
    return True, banner, verdict


def render_markdown(
    csv_path: Path, rows: list[dict[str, Any]], is_complete: bool, banner: str, verdict: str
) -> str:
    """Render Markdown summary table with completeness caveat."""
    lines = [
        "# LeanBridge v0.2 — Controlled 5-Row Ablation Table",
        "",
        f"- **Source CSV**: `{csv_path.as_posix()}`",
        f"- **Status**: **{banner}**",
        f"- **Automated Check**: {verdict}",
        "",
        "| Row | N | Comp | AxFree | Unit | DiffAvg | MutKill | OverR | BehPass | RERR | TotalTokens | BehPass per 10k Tokens |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for r in rows:
        lines.append(
            f"| `{r['Row']}` | {r['N']} | {r['Comp']} | {r['AxFree']} | {r['Unit']} | "
            f"{r['DiffAvg']:.3f} | {r['MutKill']:.3f} | {r['OverR']} | {r['BehPass']} | "
            f"{r['RERR']} | {r['TotalTokens']:,} | {r['BehPassPer10k']:.2f} |"
        )
    lines.extend(
        [
            "",
            "*Metric definitions: `AxFree` = `compiled && sorry_free && axiom_free`; "
            "`BehPass` = `compiled && sorry_free && axiom_free && veribench_unit_pass && "
            "diff_oracle_pass_rate == 1.0 && !over_restrictive_false_spec && mutant_kill_rate >= 0.8`.*",
        ]
    )
    if not is_complete:
        lines.append(
            "*Caveat: Rows 2–4 contain `RUNTIME_ERROR` cells from external API quota exhaustion; "
            "averages over `N=10` include zero-scored error cells.*"
        )
    lines.append("")
    return "\n".join(lines)


def render_latex(
    csv_path: Path, rows: list[dict[str, Any]], is_complete: bool, banner: str, verdict: str
) -> str:
    """Render LaTeX booktabs table with completeness caveat."""
    caveat_note = (
        f"\\textit{{Warning: {banner}.}}"
        if not is_complete
        else f"\\textit{{{banner}. {verdict}}}"
    )
    lines = [
        "% Auto-generated by src/generate_paper_tables.py — do not hand-edit",
        f"% Source CSV: {csv_path.as_posix()}",
        f"% {banner}",
        f"% {verdict}",
        "\\begin{table}[t]",
        "  \\centering",
        "  \\small",
        "  \\setlength{\\tabcolsep}{4pt}",
        "  \\begin{tabular}{lrrrrrrrrrrr}",
        "    \\toprule",
        "    Row & N & Comp & AxFree & Unit & DiffAvg & MutKill & OverR & BehPass & RERR & TotalTokens & Beh/10kTok \\\\",
        "    \\midrule",
    ]
    for r in rows:
        label = r["Row"].replace("_", "\\_")
        lines.append(
            f"    {label} & {r['N']} & {r['Comp']} & {r['AxFree']} & {r['Unit']} & "
            f"{r['DiffAvg']:.3f} & {r['MutKill']:.3f} & {r['OverR']} & {r['BehPass']} & "
            f"{r['RERR']} & {r['TotalTokens']:,} & {r['BehPassPer10k']:.2f} \\\\"
        )
    lines.extend(
        [
            "    \\bottomrule",
            "  \\end{tabular}",
            f"  \\caption{{LeanBridge v0.2 5-row controlled ablation from \\texttt{{{csv_path.as_posix().replace('_', '\\_')}}}. {caveat_note}}}",
            "  \\label{tab:leanbridge_v02_ablation}",
            "\\end{table}",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate Markdown and LaTeX ablation tables.")
    parser.add_argument(
        "--csv",
        default="results/ablation_20261213_131833.csv",
        help="Path to input ablation CSV.",
    )
    parser.add_argument(
        "--out-dir",
        default="docs",
        help="Output directory for ablation_tables_latest.{md,tex}.",
    )
    args = parser.parse_args()

    csv_path = Path(args.csv)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    df = pd.read_csv(csv_path)
    rows, total_cells, total_rerr = compute_summary(df)
    is_complete, banner, verdict = evaluate_completeness(rows, total_cells, total_rerr)

    if not is_complete:
        print("=" * 72)
        print(f"WARNING: {banner}")
        print(verdict)
        print("=" * 72)
    else:
        print(banner)
        print(verdict)

    md_path = out_dir / "ablation_tables_latest.md"
    tex_path = out_dir / "ablation_tables_latest.tex"
    md_path.write_text(render_markdown(csv_path, rows, is_complete, banner, verdict), encoding="utf-8")
    tex_path.write_text(render_latex(csv_path, rows, is_complete, banner, verdict), encoding="utf-8")
    print(f"Wrote {md_path} and {tex_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
