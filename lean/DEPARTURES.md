# Paper-to-Lean Representation Notes (`DEPARTURES.md`)

**Zero mathematical gaps (`Bucket B = 0`).** Every original main theorem and lemma in [`paper/matrix-multinomial-schatten-majorization.pdf`](../paper/matrix-multinomial-schatten-majorization.pdf) — the sharp $`8/9`$ trinomial and $`13/16`$ four-matrix multinomial bounds with exact attainment witnesses, the regular planar polygon POVM law for every $`m \ge 3`$, the standalone block-cancellation projection lemma (Lemma 5), universal Ky Fan Hermitian sandwich majorization and Schatten $`S_p`$ ($`p \ge 1`$) dominance, the full Schatten $`S_p`$ ($`1 \le p \le \infty`$) contraction parallelogram with Courant–Fischer spectral mirror bounds, and all boundary counterexamples — is formally verified in Lean 4 across all **8 original Table A comparator-checked theorems** and **five independent kernels in three languages**, with all classical prerequisites (Table B, including Proposition 3 [Douglas 1966]) also formalized end-to-end from Mathlib without external axioms.

## Bucket A — Standard Lean 4 / Mathlib Representational Choices

1. **Zero-indexed `Fin d` vs. one-indexed $`1, \dots, d`$.**
   - *Manuscript:* Indexes sorted eigenvalues and singular values from $`1`$ to $`d`$ ($`\lambda_1 \ge \dots \ge \lambda_d`$, $`s_1 \ge \dots \ge s_d`$).
   - *Lean 4:* Indexes Mathlib `IsHermitian.eigenvalues₀` and `matrixSingularValue` from `0` to `d - 1` via `Fin d` (e.g., top eigenvalue is `eigenvalues₀ 0`, operator norm is `matrixSingularValue M 0`).

2. **Finite-dimensional Schatten $`S_p`$ and Ky Fan norms via `EuclideanSpace` continuous linear maps.**
   - *Manuscript:* Defines $`\lVert M \rVert_{(k)} = \sum_{j=1}^k s_j(M)`$ and $`\lVert M \rVert_{S_p} = (\sum_{j=1}^n s_j(M)^p)^{1/p}`$ directly on `Matrix n n ℂ`.
   - *Lean 4 (`LibF/MatrixSchatten.lean`, `LibF/KyFanDominance.lean`):* Defines `matrixSingularValue M k` via the compact-operator singular value of `matToCLM M : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n`, and proves exact equivalence `matrixSingularValue_eq_eigenvalues₀_of_posSemidef` for PSD matrices, `matrixSchattenNorm_rpow_hermitian` for Hermitian matrices (used directly in `Headline.lean`), and `matrixSchattenNorm_rpow_diagonal` for diagonal matrices.

3. **Contextual asymptotic limit, decimal approximations, and higher-dimensional remark illustration in prose.**
   - All 8 original Table A comparator-checked theorems (Theorems 1–2, Lemma 5), Table B completeness prerequisites (including Proposition 3), and 4 raw-Mathlib headline theorems (`Headline.lean`) are 100% formally verified in Lean 4 with exact rational/trigonometric bounds.
   - Contextual evaluations outside numbered theorem statements — the elementary $`m \to \infty`$ trigonometric limit $`2(1 - 3/\pi^2)`$ (`1 - 3/π^2 ≈ 0.696036449`) of Theorem 1(iii)'s exact closed form, the $`k = 3, 4`$ decimal trace norms `1.015722 > 1.015625` and `1.005145 > 1.00390625`, and Remark 4's $`m = 5, n = 3`$ rank-1 pentagonal-cone illustration `0.756927 < 0.772669` — are independently cross-checked to 60 digits (and exact SymPy arithmetic) in [`scripts/verify_flint.py`](../scripts/verify_flint.py).

## Bucket B — Avoidable Statement Weakenings or Omitted Bounds

**None (0 items).**
