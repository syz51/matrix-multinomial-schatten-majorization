# Sharp Noncommutative Quartic Matrix Multinomial Bounds and Schatten $`S_p`$ Hermitian Sandwich Majorization

[![Verification](https://github.com/syz51/matrix-multinomial-schatten-majorization/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/matrix-multinomial-schatten-majorization/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24947251.svg)](https://doi.org/10.5281/zenodo.24947251) [![Hexagon](https://img.shields.io/badge/Hexagon-2612.03128-0969da.svg)](https://hexagonmath.org/2612.03128) [![License](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/matrix-multinomial-schatten-majorization.pdf)** · **Hexagon:** [hexagon:2612.03128](https://hexagonmath.org/2612.03128) · [Zenodo Preprint (`v1.1.0`)](https://doi.org/10.5281/zenodo.25297661) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, **39 original + 2 ported Apache-2.0** Lean 4 modules, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT / SymPy verification suite.

> **Archival Split Note:** This focused manuscript (targeting *Linear Algebra and its Applications* / *SIAM J. Matrix Analysis and Applications*) is Paper 1 of three standalone papers separated from the archival compendium [`10.5281/zenodo.24864983`](https://doi.org/10.5281/zenodo.24864983) ([`PALOMAR-2026-12-06-000007`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1)), alongside companion manuscripts [`zhang-binomial-majorization-obstruction`](https://github.com/syz51/zhang-binomial-majorization-obstruction) and [`accretive-matrix-powers-jordan-ncsos`](https://github.com/syz51/accretive-matrix-powers-jordan-ncsos).

## Main Results

All **8 original Table A comparator-checked theorems** (Theorems 1–2 and Lemma 5) and **4 raw-Mathlib showcase theorems** ([`lean/Headline.lean`](lean/Headline.lean)) are machine-checked directly from Mathlib with zero `sorry` and standard Lean axioms only (known classical prerequisites formalized for completeness, such as Douglas 1966 Proposition 3, Ky Fan 1949/1951, and McCarthy–Clarkson 1967, are listed separately in Table B of [`lean/INDEX.md`](lean/INDEX.md)):

1. **Noncommutative Quartic Matrix Multinomial Bounds & Planar Polygon Law (Theorem 1):**
   - **Sharp $`m = 3`$ bound:** For all $`n \ge 1`$ and PSD $`A, B, C \in \mathcal{H}_n^+`$, $`\frac{8}{9}\,\mathrm{Re}\,\mathrm{tr}((A+B+C)^4) \le M_3^{\mathrm{ord}}(A, B, C)`$, attained at $`n = 2`$ by the regular Mercedes-Benz qubit POVM.
   - **Sharp $`m = 4`$ bound:** For all $`n \ge 1`$ and PSD $`A_0, A_1, A_2, A_3 \in \mathcal{H}_n^+`$, $`\frac{13}{16}\,\mathrm{Re}\,\mathrm{tr}((A_0+A_1+A_2+A_3)^4) \le M_4^{\mathrm{ord}}(A_0, A_1, A_2, A_3)`$, proved via an explicit 11-orbit (33-square) integer NC-SOS identity and attained at $`n = 2`$ by the planar 4-gon POVM.
   - **Planar polygon law (all $`m \ge 3`$):** For every $`m \ge 3`$, the regular planar $`m`$ polygon rank-1 PSD qubit POVM satisfies $`\sum_{r=0}^{m-1} A_r = I_2`$ and $`M_m^{\mathrm{ord}}(A_0, \dots, A_{m-1}) = 2 - \frac{6}{m^2}\cot^2(\frac{\pi}{m}) \to 2(1 - \frac{3}{\pi^2})`$.
2. **Universal Ky Fan Hermitian Sandwich Majorization & Full Schatten $`S_p`$ Contraction Parallelogram (Theorem 2, Lemma 5):**
   - **Universal Ky Fan sandwich majorization:** For every $`n \ge 1`$, $`S \in \mathcal{H}_n^+`$, and Hermitian $`H`$ with $`-S \preceq H \preceq S`$, we have $`\lVert S^2 - 2H^2 \rVert_{(k)} \le \lVert S^2 \rVert_{(k)}`$ for all $`1 \le k \le n`$ and $`\lVert S^2 - 2H^2 \rVert_{S_p}^p \le \lVert S^2 \rVert_{S_p}^p`$ for all $`p \ge 1`$.
   - **Full $`S_p`$ contraction parallelogram ($`1 \le p \le \infty`$):** For every contraction $`T`$ ($`I - T T^{\ast} \succeq 0`$) with $`W = S^{1/2} T S^{1/2}`$, $`P = W^{\ast} W`$, $`Q = W W^{\ast}`$, the symmetrized pair $`(S^2 - P - Q, P - Q)`$ satisfies the sharp $`p = 2`$ Frobenius parallelogram (used directly in Theorem 1(i)), the $`2 \le p < \infty`$ and $`1 < p \le 2`$ McCarthy–Clarkson bounds, and the $`p \in \{1, \infty\}`$ endpoint inequalities, together with the Courant–Fischer spectral mirror bound $`\lambda_j(2P - S^2) \le \lambda_j(S^2)`$ (complementing Weyl monotonicity $`\lambda_j(S^2 - 2P) \le \lambda_j(S^2)`$).
   - **Boundary counterexamples:** Explicit witnesses establish that symmetrization over $`(P, Q)`$ is necessary ($`p \in \{1, 2, 3, 4\}`$), that the quadratic exponent $`k = 2`$ cannot be increased to $`k = 3, 4`$ even for PSD $`0 \preceq H \preceq S`$, and that the $`n = 3`$ unitary-conjugation analogue fails ($`23 > 21`$).

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`paper/matrix-multinomial-schatten-majorization.pdf`](paper/matrix-multinomial-schatten-majorization.pdf) | Compiled manuscript PDF (also [`paper/matrix-multinomial-schatten-majorization.tex`](paper/matrix-multinomial-schatten-majorization.tex) and [`paper/references.bib`](paper/references.bib)) |
| [`lean/Headline.lean`](lean/Headline.lean) | 5-minute raw-Mathlib referee showcase (4 flagship theorems covering all $`1 \le p < \infty`$, zero custom definitions) |
| [`lean/Statement.lean`](lean/Statement.lean) | Proof-free specification re-exporting [`StatementMultinomial.lean`](lean/StatementMultinomial.lean) and [`StatementSchatten.lean`](lean/StatementSchatten.lean) |
| [`lean/INDEX.md`](lean/INDEX.md) | Two-table theorem-to-Lean map (Table A: 8 original theorems; Table B: known classical prerequisites) |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Paper-to-Lean representational conventions (`Bucket B = 0`) |
| [`lean/NOTICE`](lean/NOTICE) | Third-party Apache-2.0 attribution for 2 ported files from `anthropics/formal-math` |
| [`lean/README.md`](lean/README.md) | Lean 4 build, `leanchecker`, and module guide |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | Independent 60-digit FLINT/Arb + exact SymPy cross-check suite |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source & Crossref verification log + prior-art search record |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Path-filtered 5-kernel, 3-language Lean CI |
| [`.github/workflows/verify-paper-flint.yml`](.github/workflows/verify-paper-flint.yml) | Path-filtered 60-digit FLINT + Tectonic PDF CI |

## Multi-Kernel Formal Verification

All **8** original Table A theorems across [`lean/comparator-multinomial.json`](lean/comparator-multinomial.json) and [`lean/comparator-schatten.json`](lean/comparator-schatten.json) are checked in clean, unmodified upstream GitHub Actions across **five independent Lean 4 kernels in three programming languages (C++, Rust, Lean)**, while the **4** raw-Mathlib showcase theorems in [`lean/Headline.lean`](lean/Headline.lean) and all Table B completeness declarations in [`lean/Solution.lean`](lean/Solution.lean) are checked by the official C++ kernel and pure-Lean `lean4lean --fresh`:

1. **Official C++ Lean kernel** inside `bwrap`-sandboxed `lake comparator`, `lake build --wfail`, `leanchecker`, and `leanchecker-paranoid`.
2. **Rust `nanoda_bin`** (`ammkrn/nanoda_lib`) inside sandboxed `lake comparator`.
3. **Aeneas-verified Rust `con-ron --verified`** on SHA-256-verified NDJSON proof exports.
4. **Formally verified Lean `con-leche --verified`** on the same exports.
5. **Pure-Lean `lean4lean --fresh`** (`digama0/lean4lean`) replaying the full transitive closure of `Solution` and `Headline`.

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

I am an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity), and I take sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. I did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every original numbered result (Table A) directly from standard Mathlib definitions across the five independent Lean 4 kernels in three programming languages listed above, and of all Table B completeness declarations in [`lean/Solution.lean`](lean/Solution.lean) across the C++ and pure-Lean kernels (modulo the representational conventions logged in [`lean/DEPARTURES.md`](lean/DEPARTURES.md), with `Bucket B = 0`), whose exact theorem statements can be audited directly in [`lean/Headline.lean`](lean/Headline.lean), [`lean/Statement.lean`](lean/Statement.lean), and [`lean/MatrixInequalities/Defs.lean`](lean/MatrixInequalities/Defs.lean).

## License & Third-Party Attributions

- Original code, Lean 4 formalization (**39 original** `.lean` files), and verification scripts: **MIT License** ([`LICENSE`](LICENSE)).
- Manuscript text (`paper/`): **CC BY 4.0** ([`LICENSE`](LICENSE)).
- Ported third-party Lean 4 prerequisites (**2 ported** `.lean` files under `lean/MatrixInequalities/FormalMath/LinAlg/`: `PosIndex.lean` and `VonNeumann.lean`): **Apache License 2.0**, ported from [`anthropics/formal-math`](https://github.com/anthropics/formal-math) (commit `487d55985d80f85f6b749248c513ec43eae38336`, Copyright (c) 2026 Anthropic, PBC; see [`lean/NOTICE`](lean/NOTICE) and [`LICENSE`](LICENSE)).
- Citation metadata: [`CITATION.cff`](CITATION.cff).
