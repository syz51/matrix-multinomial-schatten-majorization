# Lean 4 Formalization Guide (`lean/README.md`)

This directory contains the end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`; **39 original + 2 ported Apache-2.0** `.lean` files) of **every** original theorem and lemma (Table A: 8 comparator-checked declarations) and classical prerequisite (Table B, including Proposition 3 [Douglas 1966]) in [`paper/matrix-multinomial-schatten-majorization.pdf`](../paper/matrix-multinomial-schatten-majorization.pdf), compiled with `autoImplicit = false`, zero `sorry` outside the proof-free `Statement*.lean` challenge files, and standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only.

## Where to Start Auditing (5-Minute Entry Points)

1. **[`Headline.lean`](Headline.lean):** Four flagship theorems (the sharp $`8/9`$ trinomial bound, the sharp $`13/16`$ four-matrix multinomial bound, the full $`1 \le p < \infty`$ Schatten $`S_p`$ contraction parallelogram with $`p = 2`$ attainment, and all Schatten $`S_p`$ Hermitian sandwich dominance with spectral-mirror bounds) written entirely in raw Mathlib types (`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `IsHermitian.eigenvalues`, `IsHermitian.eigenvalues₀`) with zero custom wrapper definitions.
2. **[`StatementMultinomial.lean`](StatementMultinomial.lean) & [`StatementSchatten.lean`](StatementSchatten.lean):** Proof-free specification files (`by sorry`) covering the 8 original Table A theorems, checked mechanically against [`SolutionMultinomial.lean`](SolutionMultinomial.lean) and [`SolutionSchatten.lean`](SolutionSchatten.lean) by `lake comparator` (`comparator-multinomial.json`, `comparator-schatten.json`).
3. **[`INDEX.md`](INDEX.md):** Two-table mapping separating Table A (8 original comparator-checked results) from Table B (known classical prerequisites formalized from Mathlib for completeness).
4. **[`DEPARTURES.md`](DEPARTURES.md):** Complete paper-to-Lean representation audit (`Bucket B = 0`).
5. **[`NOTICE`](NOTICE):** Third-party Apache-2.0 attribution for the 2 ported files from `anthropics/formal-math`.

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail
lake env leanchecker Solution
lake env leanchecker Headline
lake env lean MatrixInequalities/VerifyAxioms.lean
```

## Module Layout (39 Original + 2 Ported)

- `MatrixInequalities/Defs.lean`: minimal definitions shared by statements and proofs (`frobSq`, `trinomialQuarticSum`, `multinomial4QuarticSum`, `orderedQuarticMultinomialSum`, `mgonMatrix`, `omega3`, `psdSqrt`).
- `MatrixInequalities/MultinomialCore.lean`, `Multinomial4NCSOS.lean`, `MatrixMultinomial.lean`, `PlanarMgonTrig.lean`, `PlanarMgonMultinomial.lean`: Pillar 1 proofs (Douglas factorization [Table B], $`8/9`$ trinomial bound, 11-orbit integer NC-SOS $`13/16`$ proof, and the regular planar polygon law for every $`m \ge 3`$).
- `MatrixInequalities/SchattenCore.lean`, `SchattenParallelogram.lean`, `LibF/*.lean`, `LibOp/*.lean`: Pillar 2 proofs (finite-dimensional Schatten $`S_p`$ & Ky Fan norm bridge, complex Riesz–Thorin / McCarthy–Clarkson interpolation, block-cancellation Hermitian sandwich majorization, full $`1 \le p \le \infty`$ contraction parallelogram, Courant–Fischer spectral mirror bounds, and boundary counterexamples).
- `MatrixInequalities/FormalMath/LinAlg/`: von Neumann trace inequality support (2 ported Apache-2.0 files: `PosIndex.lean`, `VonNeumann.lean`, ported from `anthropics/formal-math` commit `487d55985d80f85f6b749248c513ec43eae38336`; see [`NOTICE`](NOTICE)).
