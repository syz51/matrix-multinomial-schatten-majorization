# Theorem-to-Lean Declaration Map (`INDEX.md`)

Complete 1-to-1 correspondence between [`paper/matrix-multinomial-schatten-majorization.pdf`](../paper/matrix-multinomial-schatten-majorization.pdf) and the Lean 4 formalization, separated strictly into **Table A (8 original comparator-checked results)** and **Table B (known classical prerequisites formalized from Mathlib for completeness)**.

## Table A — New Main Results & Substantive Technical Propositions (8 Comparator-Checked Theorems)

### Pillar 1 — Noncommutative Matrix Multinomial Inequalities (`comparator-multinomial.json`, 3 theorems)

| Printed Number | Paper Statement | Lean 4 Declaration | Module |
| :--- | :--- | :--- | :--- |
| **Theorem 1(i)** | Sharp $`8/9`$ trinomial bound for all PSD $`A, B, C`$ & Mercedes-Benz $`n = 2`$ POVM attainment | `MatrixInequalities.noncommutative_trinomial_eight_ninths_sharp_psd` | [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean) |
| **Theorem 1(ii)** | Sharp $`13/16`$ four-matrix multinomial bound (11-orbit integer NC-SOS) & planar 4-gon attainment | `MatrixInequalities.multinomial4_13_16_sharp_psd` | [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean) |
| **Theorem 1(iii)** | Regular planar polygon rank-1 PSD POVM ($`\sum A_r = I_2`$) & exact ordered quartic law $`2 - (6/m^2)\cot^2(\pi/m)`$ for every $`m \ge 3`$ | `MatrixInequalities.planar_mgon_ordered_multinomial_exact` | [`PlanarMgonMultinomial.lean`](MatrixInequalities/PlanarMgonMultinomial.lean) |

### Pillar 2 — Schatten $`S_p`$ Contraction Parallelogram & Hermitian Sandwich Majorization (`comparator-schatten.json`, 5 theorems)

| Printed Number | Paper Statement | Lean 4 Declaration | Module |
| :--- | :--- | :--- | :--- |
| **Lemma 5** | Spectral mirror & block-cancellation projection bound $`\mathrm{Re}\,\mathrm{tr}(E_+ X) - \mathrm{Re}\,\mathrm{tr}(E_- X) \le \lVert S^2 \rVert_{(r_+ + r_-)}`$ | `MatrixInequalities.LibF.hermitian_sandwich_block_projection_bound` | [`LibF/HermitianSandwich.lean`](MatrixInequalities/LibF/HermitianSandwich.lean) |
| **Theorem 2(i)** | Universal Ky Fan Hermitian sandwich majorization $`\lVert S^2 - 2H^2 \rVert_{(k)} \le \lVert S^2 \rVert_{(k)}`$ & Schatten $`S_p`$ ($`p \ge 1`$) dominance | `MatrixInequalities.LibF.hermitian_sandwich_kyFan_and_schatten_le` | [`LibF/HermitianSandwich.lean`](MatrixInequalities/LibF/HermitianSandwich.lean) |
| **Theorem 2(ii)** (mirror) | Courant–Fischer spectral mirror bound $`\lambda_j(2P - S^2) \le \lambda_j(S^2)`$ (with immediate Weyl-monotonicity bound $`\lambda_j(S^2 - 2P) \le \lambda_j(S^2)`$) | `MatrixInequalities.mirror_eigenvalues₀_le_psd` | [`SchattenParallelogram.lean`](MatrixInequalities/SchattenParallelogram.lean) |
| **Theorem 2(ii)** (all $`S_p`$) | Full Schatten $`S_p`$ contraction parallelogram ($`2 \le p < \infty`$, $`1 < p \le 2`$, $`p = 1`$, $`p = \infty`$, plus $`p = 2`$ exact attainment at $`S = I_2, T = E_{12}`$) | `MatrixInequalities.contraction_parallelogram_all_sp_psd` | [`SchattenParallelogram.lean`](MatrixInequalities/SchattenParallelogram.lean) |
| **Theorem 2(iii)** | Genuine boundary counterexamples (unsymmetrized $`p \in \{1,2,3,4\}`$, PSD higher powers $`k = 3, 4`$, $`n = 3`$ unitary conjugation $`23 > 21`$) | `MatrixInequalities.schatten_boundary_counterexamples` | [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean) |

## Table B — Known / Classical Prerequisites Formalized from Mathlib for Completeness

The declarations below are classical theorems reproved directly from Mathlib (or ported under Apache-2.0) to eliminate external axioms; they are **not** counted among the 8 novel Table A comparator theorems.

| Printed Number / Role | Classical Result & Attribution | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Proposition 3** | Simultaneous PSD Douglas range factorization (Known; Douglas 1966) | `MatrixInequalities.psd_sum_douglas_factorization`, `MatrixInequalities.LibF.hermitian_sandwich_douglas_factorization` | [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean), [`LibF/DouglasFactorization.lean`](MatrixInequalities/LibF/DouglasFactorization.lean) |
| Prerequisite | Ky Fan variational principle & Fan dominance theorem (Known; Fan 1949, 1951) | `MatrixInequalities.LibF.re_trace_proj_mul_le_sum_eigenvalues₀`, `MatrixInequalities.LibF.fan_dominance_schatten_rpow` | [`LibF/KyFanDominance.lean`](MatrixInequalities/LibF/KyFanDominance.lean) |
| Prerequisite | McCarthy–Clarkson Schatten $`S_p`$ inequalities via complex Riesz–Thorin interpolation (Known; McCarthy 1967) | `MatrixInequalities.LibF.mccarthy_clarkson_midpoint_ge_two`, `MatrixInequalities.LibF.mccarthy_clarkson_strong_le_two` | [`LibF/McCarthyClarkson.lean`](MatrixInequalities/LibF/McCarthyClarkson.lean) |
| Prerequisite | Finite-dimensional Courant–Fischer min-max upper bound (Known; classical) | `MatrixInequalities.LibF.eigenvalues₀_le_of_subspace` | [`LibF/CourantFischerMirror.lean`](MatrixInequalities/LibF/CourantFischerMirror.lean) |
| Prerequisite | Von Neumann trace inequality (Known; von Neumann 1937; ported under Apache-2.0 from `anthropics/formal-math`) | `RHLinalg.vonNeumann_trace_ineq` | [`FormalMath/LinAlg/VonNeumann.lean`](MatrixInequalities/FormalMath/LinAlg/VonNeumann.lean) |

## Elementary Wrapper-Free Showcase (`Headline.lean`)

In addition to the 8 original Table A comparator-checked theorems above, [`Headline.lean`](Headline.lean) proves four self-contained flagship theorems (`elementary_trinomial_eight_ninths`, `elementary_multinomial4_thirteen_sixteenths`, `elementary_contraction_parallelogram_all_sp`, `elementary_hermitian_sandwich_all_sp_and_mirror`) — covering the full $`1 \le p < \infty`$ Schatten $`S_p`$ contraction parallelogram and Hermitian sandwich dominance — written exclusively in raw Mathlib primitives (`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `IsHermitian.eigenvalues`, `IsHermitian.eigenvalues₀`) with zero custom definitions from `Defs.lean` or `LibF`.
