# Lean 4 Formalization Guide (`lean/README.md`)

This directory contains the end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`) of **every** numbered theorem, proposition, and lemma in [`paper/matrix-multinomial-schatten-majorization.pdf`](../paper/matrix-multinomial-schatten-majorization.pdf), compiled with `autoImplicit = false`, zero `sorry` outside the proof-free `Statement*.lean` challenge files, and standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only.

## Where to Start Auditing (5-Minute Entry Points)

1. **[`Headline.lean`](Headline.lean):** Four flagship corollaries (the sharp $`8/9`$ trinomial bound, the sharp $`13/16`$ four-matrix multinomial bound, the Frobenius contraction parallelogram, and Hermitian sandwich spectral-mirror/Frobenius dominance) written entirely in raw Mathlib types (`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `IsHermitian.eigenvalues₀`) with zero custom wrapper definitions.
2. **[`StatementMultinomial.lean`](StatementMultinomial.lean) & [`StatementSchatten.lean`](StatementSchatten.lean):** Proof-free specification files (`by sorry`) checked mechanically against [`SolutionMultinomial.lean`](SolutionMultinomial.lean) and [`SolutionSchatten.lean`](SolutionSchatten.lean) by `lake comparator` (`comparator-multinomial.json`, `comparator-schatten.json`).
3. **[`INDEX.md`](INDEX.md):** 1-to-1 mapping from every printed theorem, proposition, and lemma in the PDF to its exact Lean declaration and module.
4. **[`DEPARTURES.md`](DEPARTURES.md):** Complete paper-to-Lean representation audit (`Bucket B = 0`).

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail
lake env leanchecker Solution
lake env leanchecker Headline
lake env lean MatrixInequalities/VerifyAxioms.lean
```

## Module Layout

- `MatrixInequalities/Defs.lean`: minimal definitions shared by statements and proofs (`frobSq`, `trinomialQuarticSum`, `multinomial4QuarticSum`, `orderedQuarticMultinomialSum`, `mgonMatrix`, `omega3`, `psdSqrt`).
- `MatrixInequalities/MultinomialCore.lean`, `Multinomial4NCSOS.lean`, `MatrixMultinomial.lean`, `PlanarMgonTrig.lean`, `PlanarMgonMultinomial.lean`: Pillar 1 proofs (Douglas factorization, $`8/9`$ trinomial bound, 11-orbit integer NC-SOS $`13/16`$ proof, and the regular planar polygon law for every $`m \ge 3`$).
- `MatrixInequalities/SchattenCore.lean`, `SchattenParallelogram.lean`, `LibF/*.lean`, `LibOp/*.lean`: Pillar 2 proofs (finite-dimensional Schatten $`S_p`$ & Ky Fan norm bridge, complex Riesz–Thorin / McCarthy–Clarkson interpolation, block-cancellation Hermitian sandwich majorization, full $`1 \le p \le \infty`$ contraction parallelogram, and boundary counterexamples).
- `MatrixInequalities/FormalMath/LinAlg/`: von Neumann trace inequality support (`PosIndex.lean`, `VonNeumann.lean`, Apache-2.0, ported from `anthropics/formal-math`).
