# LeanBridge v0.2 — Controlled 5-Row Ablation Table

- **Source CSV**: `results/ablation_20261213_131833.csv`
- **Status**: **INCOMPLETE RUN — DO NOT CLAIM ROW 4 > ROW 1 (42/50 cells completed, 8 RUNTIME_ERROR)**
- **Automated Check**: VERDICT: PENDING / BLOCKED (incomplete ablation; resume required before Row 4 vs Row 1 claim).

| Row | N | Comp | AxFree | Unit | DiffAvg | MutKill | OverR | BehPass | RERR | TotalTokens | BehPass per 10k Tokens |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Row 0: baseline` | 10 | 2 | 2 | 2 | 0.200 | 0.100 | 0 | 1 | 0 | 15,140 | 0.66 |
| `Row 1: v0.1_4096` | 10 | 5 | 5 | 4 | 0.433 | 0.343 | 0 | 2 | 0 | 136,829 | 0.15 |
| `Row 2: v0.1_sideA` | 10 | 3 | 3 | 3 | 0.300 | 0.271 | 0 | 2 | 2 | 108,045 | 0.19 |
| `Row 3: v0.1_sideB` | 10 | 2 | 2 | 2 | 0.200 | 0.200 | 0 | 2 | 3 | 98,272 | 0.20 |
| `Row 4: v0.1_both` | 10 | 2 | 2 | 2 | 0.200 | 0.200 | 0 | 2 | 3 | 98,272 | 0.20 |

*Metric definitions: `AxFree` = `compiled && sorry_free && axiom_free`; `BehPass` = `compiled && sorry_free && axiom_free && veribench_unit_pass && diff_oracle_pass_rate == 1.0 && !over_restrictive_false_spec && mutant_kill_rate >= 0.8`.*
*Caveat: Rows 2–4 contain `RUNTIME_ERROR` cells from external API quota exhaustion; averages over `N=10` include zero-scored error cells.*
