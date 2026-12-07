import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Core Definitions (`MatrixInequalities.Defs`)

Minimal human-auditable definitions shared between the proof-free theorem specifications
(`Statement*.lean`) and the zero-`sorry` proof modules (`Solution*.lean`):

1. `frobSq`: squared Frobenius (Hilbert–Schmidt) norm `‖M‖_F² = Re tr(Mᴴ M)`;
2. `trinomialQuarticSum`, `multinomial4QuarticSum`, `orderedQuarticMultinomialSum`:
   ordered quartic multinomial matrix sums (`m = 3`, `m = 4`, and arbitrary `m ≥ 1`);
3. `omega3`, `mgonRoot`, `mgonPhase`, `mgonMatrix`: regular planar `m`-gon rank-1 PSD qubit POVM;
4. `psdSqrt`: unique positive semidefinite square root `A^{1/2}` of a PSD matrix `A`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

section CoreDefs

variable {n : Type*} [Fintype n]

/-- Squared Frobenius (Hilbert–Schmidt) norm `‖M‖_F² = Re tr(Mᴴ M)`. -/
def frobSq (M : Matrix n n ℂ) : ℝ :=
  ((Mᴴ * M).trace).re

/-- Ordered quartic trinomial matrix sum for three matrices `A, B, C : Matrix n n ℂ`:
`M_3(A, B, C) = ∑_{a+b+c=4} C(4; a, b, c) Re tr(A^a B^b C^c)`. -/
def trinomialQuarticSum (A B C : Matrix n n ℂ) : ℝ :=
  ((A * A * A * A).trace).re + ((B * B * B * B).trace).re + ((C * C * C * C).trace).re
  + 4 * ((A * A * A * B).trace).re + 4 * ((A * B * B * B).trace).re
  + 4 * ((A * A * A * C).trace).re + 4 * ((A * C * C * C).trace).re
  + 4 * ((B * B * B * C).trace).re + 4 * ((B * C * C * C).trace).re
  + 6 * ((A * A * B * B).trace).re + 6 * ((A * A * C * C).trace).re + 6 * ((B * B * C * C).trace).re
  + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re

/-- Ordered quartic 4-matrix multinomial sum for `A, B, C, D : Matrix n n ℂ`:
`M_4(A, B, C, D) = ∑_{a+b+c+d=4} C(4; a, b, c, d) Re tr(A^a B^b C^c D^d)`. -/
def multinomial4QuarticSum (A B C D : Matrix n n ℂ) : ℝ :=
  ((A * A * A * A).trace).re + ((B * B * B * B).trace).re +
    ((C * C * C * C).trace).re + ((D * D * D * D).trace).re
  + 4 * ((A * A * A * B).trace).re + 6 * ((A * A * B * B).trace).re + 4 * ((A * B * B * B).trace).re
  + 4 * ((A * A * A * C).trace).re + 6 * ((A * A * C * C).trace).re + 4 * ((A * C * C * C).trace).re
  + 4 * ((A * A * A * D).trace).re + 6 * ((A * A * D * D).trace).re + 4 * ((A * D * D * D).trace).re
  + 4 * ((B * B * B * C).trace).re + 6 * ((B * B * C * C).trace).re + 4 * ((B * C * C * C).trace).re
  + 4 * ((B * B * B * D).trace).re + 6 * ((B * B * D * D).trace).re + 4 * ((B * D * D * D).trace).re
  + 4 * ((C * C * C * D).trace).re + 6 * ((C * C * D * D).trace).re + 4 * ((C * D * D * D).trace).re
  + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re
  + 12 * ((A * A * B * D).trace).re + 12 * ((A * B * B * D).trace).re + 12 * ((A * B * D * D).trace).re
  + 12 * ((A * A * C * D).trace).re + 12 * ((A * C * C * D).trace).re + 12 * ((A * C * D * D).trace).re
  + 12 * ((B * B * C * D).trace).re + 12 * ((B * C * C * D).trace).re + 12 * ((B * C * D * D).trace).re
  + 24 * ((A * B * C * D).trace).re

/-- Ordered quartic multinomial sum
`M_4^{(m)}(A) = ∑_{a_0 + ⋯ + a_{m-1} = 4} C(4; a_0, …, a_{m-1}) Re tr(A_0^{a_0} ⋯ A_{m-1}^{a_{m-1}})`
for an ordered `m`-tuple of matrices `A : Fin m → Matrix n n ℂ`. -/
noncomputable def orderedQuarticMultinomialSum {m : ℕ} (A : Fin m → Matrix n n ℂ) : ℝ :=
  (∑ a : Fin m, ((A a * A a * A a * A a).trace).re)
  + 4 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      (((A p.1 * A p.1 * A p.1 * A p.2).trace).re + ((A p.1 * A p.2 * A p.2 * A p.2).trace).re)
  + 6 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      ((A p.1 * A p.1 * A p.2 * A p.2).trace).re
  + 12 * ∑ t ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
      (((A t.1 * A t.1 * A t.2.1 * A t.2.2).trace).re
        + ((A t.1 * A t.2.1 * A t.2.1 * A t.2.2).trace).re
        + ((A t.1 * A t.2.1 * A t.2.2 * A t.2.2).trace).re)
  + 24 * ∑ q ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
      ((A q.1 * A q.2.1 * A q.2.2.1 * A q.2.2.2).trace).re

/-- Primitive `m`-th root of unity `ζ_m = exp(2πi / m)`. -/
noncomputable def mgonRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- `r`-th planar `m`-gon phase `z_r = ζ_m^r = exp(2πi r / m)`. -/
noncomputable def mgonPhase (m : ℕ) (r : Fin m) : ℂ :=
  mgonRoot m ^ r.1

/-- `r`-th rank-1 PSD qubit POVM effect of the regular planar `m`-gon:
`A_r = (1 / m) !![1, star z_r; z_r, 1]`. -/
noncomputable def mgonMatrix (m : ℕ) (r : Fin m) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 : ℂ) / (m : ℂ)) • !![(1 : ℂ), star (mgonPhase m r); mgonPhase m r, 1]

/-- Primitive cube root of unity `ω₃ = -1/2 + i √3 / 2`. -/
noncomputable def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Positive semidefinite square root `A^{1/2} = U diag(√λ_i) Uᴴ` of a PSD matrix `A`. -/
noncomputable def psdSqrt {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) : Matrix m m ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix m m ℂ) hA.isHermitian.eigenvectorUnitary
    (Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)))

end CoreDefs

end MatrixInequalities
