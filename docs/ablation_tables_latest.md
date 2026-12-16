# LeanBridge v0.2 — Controlled 5-Row Ablation Table

- **Source CSV**: `results/ablation_20261213_131833.csv`
- **Status**: **COMPLETE RUN (50/50 cells completed, 0 RUNTIME_ERROR)**
- **Automated Check**: VERDICT: PASS — Row 4 BehPass (3) > Row 1 BehPass (2), Row 4 OverR = 0.

| Row | N | Comp | AxFree | Unit | DiffAvg | MutKill | OverR | BehPass | RERR | TotalTokens | BehPass per 10k Tokens |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Row 0: baseline` | 10 | 2 | 2 | 2 | 0.200 | 0.100 | 0 | 1 | 0 | 15,140 | 0.66 |
| `Row 1: v0.1_4096` | 10 | 5 | 5 | 4 | 0.433 | 0.343 | 0 | 2 | 0 | 136,829 | 0.15 |
| `Row 2: v0.1_sideA` | 10 | 5 | 5 | 4 | 0.433 | 0.371 | 0 | 3 | 0 | 172,190 | 0.17 |
| `Row 3: v0.1_sideB` | 10 | 5 | 5 | 4 | 0.433 | 0.371 | 1 | 2 | 0 | 182,181 | 0.11 |
| `Row 4: v0.1_both` | 10 | 5 | 5 | 4 | 0.433 | 0.371 | 0 | 3 | 0 | 181,785 | 0.17 |

*Metric definitions: `AxFree` = `compiled && sorry_free && axiom_free`; `BehPass` = `compiled && sorry_free && axiom_free && veribench_unit_pass && diff_oracle_pass_rate == 1.0 && !over_restrictive_false_spec && mutant_kill_rate >= 0.8`.*
