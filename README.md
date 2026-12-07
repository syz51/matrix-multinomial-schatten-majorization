# Sharp Noncommutative Quartic Matrix Multinomial Bounds and Schatten $`S_p`$ Hermitian Sandwich Majorization

[![Verification](https://github.com/syz51/matrix-multinomial-schatten-majorization/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/matrix-multinomial-schatten-majorization/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24947251.svg)](https://doi.org/10.5281/zenodo.24947251) [![License](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/matrix-multinomial-schatten-majorization.pdf)** · [Zenodo Preprint (`v1.0.0`)](https://doi.org/10.5281/zenodo.24947252) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT / SymPy verification suite.

> **Archival Split Note:** This focused manuscript (targeting *Linear Algebra and its Applications* / *SIAM J. Matrix Analysis and Applications*) is Paper 1 of three standalone papers separated from the archival compendium [`10.5281/zenodo.24864983`](https://doi.org/10.5281/zenodo.24864983) ([`PALOMAR-2026-12-06-000007`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1)), alongside companion manuscripts [`zhang-binomial-majorization-obstruction`](https://github.com/syz51/zhang-binomial-majorization-obstruction) and [`accretive-matrix-powers-jordan-ncsos`](https://github.com/syz51/accretive-matrix-powers-jordan-ncsos).

## Main Results

All **22 comparator-checked theorems** (Theorems 1–2, Proposition 3, Lemma 5) and **4 raw-Mathlib headline corollaries** are machine-checked directly from Mathlib with zero `sorry` and standard Lean axioms only:

1. **Noncommutative Quartic Matrix Multinomial Bounds & Planar Polygon Law (Theorem 1, Proposition 3):**
   - **Sharp $`m = 3`$ bound:** For all $`n \ge 1`$ and PSD $`A, B, C \in \mathcal{H}_n^+`$, $`\frac{8}{9}\,\mathrm{Re}\,\mathrm{tr}((A+B+C)^4) \le M_3^{\mathrm{ord}}(A, B, C)`$, attained at $`n = 2`$ by the regular Mercedes-Benz qubit POVM.
   - **Sharp $`m = 4`$ bound:** For all $`n \ge 1`$ and PSD $`A_0, A_1, A_2, A_3 \in \mathcal{H}_n^+`$, $`\frac{13}{16}\,\mathrm{Re}\,\mathrm{tr}((A_0+A_1+A_2+A_3)^4) \le M_4^{\mathrm{ord}}(A_0, A_1, A_2, A_3)`$, proved via an explicit 11-orbit (33-square) integer NC-SOS identity and attained at $`n = 2`$ by the planar 4-gon POVM.
   - **Planar polygon law (all $`m \ge 3`$):** For every $`m \ge 3`$, the regular planar $`m`$ polygon rank-1 PSD qubit POVM satisfies $`\sum_{r=0}^{m-1} A_r = I_2`$ and $`M_m^{\mathrm{ord}}(A_0, \dots, A_{m-1}) = 2 - \frac{6}{m^2}\cot^2(\frac{\pi}{m}) \to 2(1 - \frac{3}{\pi^2})`$.
2. **Universal Ky Fan Hermitian Sandwich Majorization & Full Schatten $`S_p`$ Contraction Parallelogram (Theorem 2, Lemma 5):**
   - **Universal Ky Fan sandwich majorization:** For every $`n \ge 1`$, $`S \in \mathcal{H}_n^+`$, and Hermitian $`H`$ with $`-S \preceq H \preceq S`$, we have $`\lVert S^2 - 2H^2 \rVert_{(k)} \le \lVert S^2 \rVert_{(k)}`$ for all $`1 \le k \le n`$ and $`\lVert S^2 - 2H^2 \rVert_{S_p}^p \le \lVert S^2 \rVert_{S_p}^p`$ for all $`p \ge 1`$.
   - **Full $`S_p`$ contraction parallelogram ($`1 \le p \le \infty`$):** For every contraction $`T`$ ($`I - T T^{\ast} \succeq 0`$) with $`W = S^{1/2} T S^{1/2}`$, $`P = W^{\ast} W`$, $`Q = W W^{\ast}`$, the symmetrized pair $`(S^2 - P - Q, P - Q)`$ satisfies the sharp $`p = 2`$ Frobenius parallelogram (used directly in Theorem 1(i)), the $`2 \le p < \infty`$ and $`1 < p \le 2`$ McCarthy–Clarkson bounds, and the $`p \in \{1, \infty\}`$ endpoint inequalities, together with entrywise spectral mirror bounds.
   - **Boundary counterexamples:** Explicit witnesses establish that symmetrization over $`(P, Q)`$ is necessary ($`p \in \{1, 2, 3, 4\}`$), that among integer exponents the quadratic exponent $`k = 2`$ is sharp ($`k = 1, 3, 4`$ fail), and that the $`n = 3`$ unitary-conjugation analogue fails ($`23 > 21`$).

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`paper/matrix-multinomial-schatten-majorization.pdf`](paper/matrix-multinomial-schatten-majorization.pdf) | Compiled manuscript PDF (also [`paper/matrix-multinomial-schatten-majorization.tex`](paper/matrix-multinomial-schatten-majorization.tex) and [`paper/references.bib`](paper/references.bib)) |
| [`lean/Headline.lean`](lean/Headline.lean) | 5-minute raw-Mathlib referee showcase (4 flagship corollaries, zero custom definitions) |
| [`lean/Statement.lean`](lean/Statement.lean) | Proof-free specification re-exporting [`StatementMultinomial.lean`](lean/StatementMultinomial.lean) and [`StatementSchatten.lean`](lean/StatementSchatten.lean) |
| [`lean/INDEX.md`](lean/INDEX.md) | 1-to-1 theorem-number-to-Lean-declaration map across both comparator shards |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Paper-to-Lean representational conventions (`Bucket B = 0`) |
| [`lean/README.md`](lean/README.md) | Lean 4 build, `leanchecker`, and module guide |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | Independent 60-digit FLINT/Arb + exact SymPy cross-check suite |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source & Crossref verification log + prior-art search record |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Unmodified upstream 5-kernel, 3-language CI + FLINT + Tectonic pipeline |

## Multi-Kernel Formal Verification

Every push runs **five independent Lean 4 kernels across three programming languages (C++, Rust, Lean)** in clean GitHub Actions CI:

1. **Official C++ Lean kernel** inside `bwrap`-sandboxed `lake comparator`, `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`.
2. **Rust `nanoda_bin`** (`ammkrn/nanoda_lib`) inside sandboxed `lake comparator`.
3. **Aeneas-verified Rust `con-ron --verified`** on SHA-256-verified NDJSON proof exports.
4. **Formally verified Lean `con-leche --verified`** on the same exports.
5. **Pure-Lean `lean4lean --fresh Headline`** (`digama0/lean4lean`) replaying the full transitive closure.

To reproduce locally:

```bash
# Lean 4 build + C++ kernel replay + axiom audit
cd lean && lake exe cache get && lake build --wfail
lake env leanchecker Solution && lake env leanchecker Headline
lake env lean MatrixInequalities/VerifyAxioms.lean

# Independent 60-digit FLINT / SymPy cross-checks
cd ../scripts && uv run python verify_flint.py
```

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed in Section 4 (modulo the representational conventions logged in [`lean/DEPARTURES.md`](lean/DEPARTURES.md)), whose exact theorem statements can be audited directly in [`lean/MatrixInequalities/Defs.lean`](lean/MatrixInequalities/Defs.lean), [`lean/Statement.lean`](lean/Statement.lean), and [`lean/Headline.lean`](lean/Headline.lean).
