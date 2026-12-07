# Theorem-to-Lean Declaration Map (`INDEX.md`)

Complete 1-to-1 correspondence between the numbered results in [`paper/matrix-multinomial-schatten-majorization.pdf`](../paper/matrix-multinomial-schatten-majorization.pdf) and the **22 theorems** checked by the two sharded comparator configs (`comparator-multinomial.json`, `comparator-schatten.json`) across five independent Lean 4 kernels in three languages.

## Pillar 1 — Noncommutative Matrix Multinomial Inequalities (`comparator-multinomial.json`, 8 theorems)

| Printed Number | Paper Statement | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Proposition 3** | Simultaneous PSD Douglas range factorization ($`R^2 = A+B+C`$, $`R E_X^{\ast} E_X R = X`$) | `MatrixInequalities.psd_sum_douglas_factorization` | [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean) |
| **Theorem 1(i)** | Sharp $`8/9`$ trinomial bound for all PSD $`A, B, C`$ & Mercedes-Benz POVM attainment | `MatrixInequalities.noncommutative_trinomial_eight_ninths_psd`, `MatrixInequalities.mercedes_benz_povm_sharpness_psd` | [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean) |
| **Theorem 1(ii)** | Sharp $`13/16`$ four-matrix multinomial bound (11-orbit integer NC-SOS) & planar 4-gon attainment | `MatrixInequalities.multinomial4_13_16_bound_psd`, `MatrixInequalities.multinomial4_planar_4gon_sharpness_psd` | [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean) |
| **Theorem 1(iii)** | Regular planar polygon rank-1 PSD POVM ($`\sum A_r = I_2`$) & exact ordered quartic law $`2 - (6/m^2)\cot^2(\pi/m)`$ for every $`m \ge 3`$ ($`m = 3, 4`$ specialization) | `MatrixInequalities.orderedQuarticMultinomialSum_three`, `MatrixInequalities.orderedQuarticMultinomialSum_four`, `MatrixInequalities.planar_mgon_ordered_multinomial_exact` | [`PlanarMgonMultinomial.lean`](MatrixInequalities/PlanarMgonMultinomial.lean) |

## Pillar 2 — Schatten $`S_p`$ Contraction Parallelogram & Hermitian Sandwich Majorization (`comparator-schatten.json`, 14 theorems)

| Printed Number | Paper Statement | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Lemma 5** | Spectral mirror & block-cancellation projection bound $`\mathrm{Re}\,\mathrm{tr}(E_+ X) - \mathrm{Re}\,\mathrm{tr}(E_- X) \le \lVert S^2 \rVert_{(r_+ + r_-)}`$ | `MatrixInequalities.LibF.hermitian_sandwich_block_projection_bound` | [`LibF/HermitianSandwich.lean`](MatrixInequalities/LibF/HermitianSandwich.lean) |
| **Theorem 2(i)** | Universal Ky Fan Hermitian sandwich majorization $`\lVert S^2 - 2H^2 \rVert_{(k)} \le \lVert S^2 \rVert_{(k)}`$ & Schatten $`S_p`$ ($`p \ge 1`$) dominance | `MatrixInequalities.LibF.hermitian_sandwich_kyFan_le`, `MatrixInequalities.LibF.hermitian_sandwich_schatten_rpow_le` | [`LibF/HermitianSandwich.lean`](MatrixInequalities/LibF/HermitianSandwich.lean) |
| **Theorem 2(ii)** | Full Schatten $`S_p`$ contraction parallelogram ($`p = 2`$ Frobenius & $`S = I_2, T = E_{12}`$ attainment, $`2 \le p`$, $`1 < p \le 2`$, $`p = 1`$, $`p = \infty`$) & spectral mirror bounds | `MatrixInequalities.contraction_self_commutator_parallelogram_psd`, `MatrixInequalities.contraction_parallelogram_sharp_witness`, `MatrixInequalities.mirror_eigenvalues₀_le_psd`, `MatrixInequalities.contraction_parallelogram_schatten_ge_two_psd`, `MatrixInequalities.contraction_parallelogram_schatten_le_two_psd`, `MatrixInequalities.contraction_parallelogram_schatten_one_psd`, `MatrixInequalities.contraction_parallelogram_opNorm_psd` | [`SchattenParallelogram.lean`](MatrixInequalities/SchattenParallelogram.lean), [`MultinomialCore.lean`](MatrixInequalities/MultinomialCore.lean) |
| **Theorem 2(iii)** | Boundary counterexamples (unsymmetrized $`p \in \{1,2,3,4\}`$, sandwich integer exponents $`k = 1, 3, 4`$, $`n = 3`$ unitary conjugation) | `MatrixInequalities.unsymmetrized_sp_witnesses_schatten`, `MatrixInequalities.hermitian_sandwich_pow1_counterexample`, `MatrixInequalities.hermitian_sandwich_pow3_pow4_psd_counterexamples`, `MatrixInequalities.hermitian_sandwich_d3_cayley_unitary_counterexample` | [`SchattenParallelogram.lean`](MatrixInequalities/SchattenParallelogram.lean), [`MatrixMultinomial.lean`](MatrixInequalities/MatrixMultinomial.lean) |

## Elementary Wrapper-Free Showcase (`Headline.lean`)

In addition to the 22 comparator-checked theorems above, [`Headline.lean`](Headline.lean) proves four self-contained flagship corollaries (`elementary_trinomial_eight_ninths`, `elementary_multinomial4_thirteen_sixteenths`, `elementary_contraction_frobenius_parallelogram`, `elementary_hermitian_sandwich_spectral_and_frob`) written exclusively in raw Mathlib expressions with zero custom definitions from `Defs.lean`.
