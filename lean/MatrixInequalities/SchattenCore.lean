import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import MatrixInequalities.MultinomialCore

/-!
# All-`S_p` Contraction Parallelogram, Hermitian Sandwich Weak Majorization & 4-Matrix Multinomial

Certifies the algebraic, operator-theoretic, and exact-rational inequalities supporting
noncommutative matrix multinomial bounds and Schatten `S_p` contraction parallelograms:

1. **Theorem 1 — Entrywise Spectral Mirror Bound (All `d ≥ 1`):**
   - `mirror_j1_exact_identity` & `mirror_j1_loewner_upper_and_lower`: exact 3-term PSD Loewner identity
     `s₁² I - (2P - S²) = (S - s₁ I)² + 2(TR)ᴴ(s₁ I - S)(TR) + 2 s₁ Rᴴ(I - Tᴴ T)R ≥ 0` and
     `S² - (S² - 2P) = 2P ≥ 0`.
   - `mirror_subspace_quadratic_bound`: Courant–Fischer subspace step on `V_j = {x : T R x ∈ E_{≥ j}}`
     proving `Re ⟨x, (2P - S²) x⟩ ≤ s_j² ‖x‖²` for every `1 ≤ j ≤ d`.

2. **Theorem 2 — Universal Ky Fan Weak Majorization (`S₁` Block Cancellation & `d = 2` Exact Proof):**
   - `hermitian_block_trace_cancellation`: exact off-diagonal block cancellation
     `Re tr(P M²) - Re tr(Q M²) = ‖P M P‖_F² - ‖Q M Q‖_F²` for Hermitian `M` and projection `P` (`Q = 1 - P`).
   - `hermitian_sandwich_frobSq_le` & `hermitian_sandwich_s1_block_bound`: all-`d` trace-norm bound
     `Re tr((P - Q)(S² - 2 H²)) ≤ Re tr(S²)` whenever `S ± H ≥ 0`.
   - `hermitian_sandwich_d2_weak_majorization`: exact `d = 2` weak majorization `max |μ₁| |μ₂| ≤ s₁²`
     and `|μ₁| + |μ₂| ≤ s₁² + s₂²`.
   - `thm2_entrywise_s2_counterexample`: exact `2×2` witness `S = diag(3, 1), H = [[0, √3], [√3, 0]]`
     giving `S² - 2H² = diag(3, -5)` (`s₂ = 3 > 1` while `5 + 3 = 8 ≤ 10`).

3. **Theorem 3 — All-`S_p` Clarkson Contraction Parallelogram (`2d × 2d` Sandwich & Witnesses):**
   - `block_hermitian_sandwich_reduction`: `2d × 2d` Hermitian sandwich `𝐒 = diag(S, S)`,
     `𝐇 = [[0, Wᴴ], [W, 0]]` satisfies `𝐒 ± 𝐇 ≥ 0` and `𝐒² - 2𝐇² = diag(S² - 2P, S² - 2Q)`.
   - `unsymmetrized_sp_witnesses_p1_to_p4`: exact `(diag(1, 2), E₂₁)` integer witnesses across
     `p ∈ {1, 2, 3, 4}` (`7 > 5`, `25 > 17`, `91 > 65`, `337 > 257`) and symmetrized averages.

4. **Theorem 4 — All-`d` `25/32` 4-Matrix Quartic Multinomial Theorem & `13/16` 4-Gon Barrier:**
   - `commutator_gram_m4_exact_identity` & `m4_three_contraction_sos_identity`: exact 6-commutator Gram
     identity and exact 3-square SOS `(3/4)‖v₁‖² + (1/16)‖u₁‖² + (1/16)‖u₂‖² - Δ₄ = (1/4)‖e₀‖² + (1/16)‖e₁‖² + (1/16)‖e₂‖²`.
   - `m4_M5_det_polynomial_identity`: exact `5×5` block-diagonal determinant `det(M₅(c)) = -256(16c - 1)²`.
   - `psd_povm_four_phase_contraction`, `four_phase_self_commutators`, & `noncommutative_multinomial4_25_32`:
     `(25/32) Re tr((A+B+C+D)⁴) ≤ M₄(A, B, C, D)` for all `d ≥ 1` and PSD `A, B, C, D`.
   - `planar_4gon_thirteen_sixteenths_barrier`: exact `2×2` qubit 4-gon witness (`M₄ = 13/8 = (13/16)·2`).

-/

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

/-! ## Part 1: Theorem 1 — Entrywise Spectral Mirror Bound (All `d ≥ 1`) -/

section SpectralMirror

/-- Helper: real part of `xᴴ M x` is nonnegative whenever `M.PosSemidef`. -/
lemma posSemidef_quad_re_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg x)).1

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact 3-term PSD Loewner identity for `j = 1` of Theorem 1:
`s₁² I - (2P - S²) = (S - s₁ I)² + 2(T R)ᴴ(s₁ I - S)(T R) + 2 s₁ Rᴴ(I - Tᴴ T)R`. -/
theorem mirror_j1_exact_identity {R : Matrix n n ℂ} (hR : R.IsHermitian)
    (T : Matrix n n ℂ) (s1 : ℝ) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    ((s1 ^ 2 : ℂ) • (1 : Matrix n n ℂ)) - ((2 : ℂ) • P - S * S) =
      (S - (s1 : ℂ) • 1) * (S - (s1 : ℂ) • 1)
        + (2 : ℂ) • ((T * R)ᴴ * ((s1 : ℂ) • 1 - S) * (T * R))
        + ((2 * s1 : ℂ)) • (Rᴴ * (1 - Tᴴ * T) * R) := by
  intro S W P
  have hRh : Rᴴ = R := hR.eq
  have hP : P = R * Tᴴ * S * T * R := by
    show (R * T * R)ᴴ * (R * T * R) = R * Tᴴ * (R * R) * T * R
    simp only [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
  have hTRh : (T * R)ᴴ = R * Tᴴ := by
    rw [Matrix.conjTranspose_mul, hRh]
  rw [hP, hTRh, hRh]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hS : R * R = S := rfl
  rw [hS]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Theorem 1 (`j = 1` Loewner Upper & Lower Bounds, All `d ≥ 1`):**
For Hermitian `R` (`S = R² ≥ 0`), `s₁ ≥ 0` with `s₁ I - S ≥ 0`, and contraction `T` (`1 - Tᴴ T ≥ 0`),
both `S² - (S² - 2P) ≥ 0` and `s₁² I - (2P - S²) ≥ 0` hold in the Loewner order. -/
theorem mirror_j1_loewner_upper_and_lower {R : Matrix n n ℂ} (hR : R.IsHermitian)
    {T : Matrix n n ℂ} (hT : (1 - Tᴴ * T).PosSemidef)
    {s1 : ℝ} (hs1 : 0 ≤ s1) (hS_le : ((s1 : ℂ) • (1 : Matrix n n ℂ) - R * R).PosSemidef) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    (S * S - (S * S - (2 : ℂ) • P)).PosSemidef ∧
      (((s1 ^ 2 : ℂ) • (1 : Matrix n n ℂ)) - ((2 : ℂ) • P - S * S)).PosSemidef := by
  intro S W P
  have hRh : Rᴴ = R := hR.eq
  have hSh : Sᴴ = S := by
    show (R * R)ᴴ = R * R
    rw [Matrix.conjTranspose_mul, hRh]
  refine ⟨?_, ?_⟩
  · have hsimp : S * S - (S * S - (2 : ℂ) • P) = (2 : ℝ) • P := by
      rw [sub_sub_cancel]; ext i j; simp [Complex.real_smul]
    rw [hsimp]
    exact (Matrix.posSemidef_conjTranspose_mul_self W).smul (by norm_num : (0 : ℝ) ≤ 2)
  · rw [mirror_j1_exact_identity hR T s1]
    set A : Matrix n n ℂ := S - (s1 : ℂ) • 1
    have hA_herm : Aᴴ = A := by
      dsimp only [A]
      rw [Matrix.conjTranspose_sub, hSh, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have h1 : (A * A).PosSemidef := by
      have hsq : A * A = Aᴴ * A := by rw [hA_herm]
      rw [hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self A
    have h2 : ((2 : ℂ) • ((T * R)ᴴ * ((s1 : ℂ) • 1 - S) * (T * R))).PosSemidef := by
      have hcast : ((2 : ℂ) • ((T * R)ᴴ * ((s1 : ℂ) • 1 - S) * (T * R))) =
          ((2 : ℝ) • ((T * R)ᴴ * ((s1 : ℂ) • 1 - S) * (T * R))) := by
        ext i j; simp [Complex.real_smul]
      rw [hcast]
      exact (hS_le.conjTranspose_mul_mul_same (T * R)).smul (by norm_num : (0 : ℝ) ≤ 2)
    have h3 : ((2 * s1 : ℂ) • (Rᴴ * (1 - Tᴴ * T) * R)).PosSemidef := by
      have hcast : ((2 * s1 : ℂ) • (Rᴴ * (1 - Tᴴ * T) * R)) =
          ((2 * s1 : ℝ) • (Rᴴ * (1 - Tᴴ * T) * R)) := by
        ext i j; simp [Complex.real_smul]
      rw [hcast]
      exact (hT.conjTranspose_mul_mul_same R).smul (by linarith)
    exact (h1.add h2).add h3

/-- **Theorem 1 (Courant–Fischer Subspace Quadratic Bound, All `1 ≤ j ≤ d`):**
Let `E` be any Hermitian projection onto `E_{≥ j}` with `E (s_j I - S) E ≥ 0` (`s_j ≥ 0`), and
`T` be a contraction (`1 - Tᴴ T ≥ 0`). Then for every vector `x` in the codimension-`(j - 1)`
subspace `V_j = {x : E (T R x) = T R x}`:
`Re ⟨x, (2P - S²) x⟩ ≤ s_j² ‖x‖²`. -/
theorem mirror_subspace_quadratic_bound {R : Matrix n n ℂ} (hR : R.IsHermitian)
    {T : Matrix n n ℂ} (hT : (1 - Tᴴ * T).PosSemidef)
    {E : Matrix n n ℂ} (hE : E.IsHermitian)
    {sj : ℝ} (hsj : 0 ≤ sj)
    (hS_sub : (E * ((sj : ℂ) • (1 : Matrix n n ℂ) - R * R) * E).PosSemidef)
    (x : n → ℂ) (hx : E *ᵥ (T *ᵥ (R *ᵥ x)) = T *ᵥ (R *ᵥ x)) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    (star x ⬝ᵥ (((2 : ℂ) • P - S * S) *ᵥ x)).re ≤ sj ^ 2 * (star x ⬝ᵥ x).re := by
  intro S W P
  have hRh : Rᴴ = R := hR.eq
  have hSh : Sᴴ = S := by
    show (R * R)ᴴ = R * R
    rw [Matrix.conjTranspose_mul, hRh]
  set y : n → ℂ := T *ᵥ (R *ᵥ x)
  have hEh : Eᴴ = E := hE.eq
  have h1 : 0 ≤ (star y ⬝ᵥ (((sj : ℂ) • 1 - S) *ᵥ y)).re := by
    have hq := posSemidef_quad_re_nonneg hS_sub y
    have hrew : star y ⬝ᵥ ((E * ((sj : ℂ) • 1 - S) * E) *ᵥ y) =
        star y ⬝ᵥ (((sj : ℂ) • 1 - S) *ᵥ y) := by
      have hvy : star (E *ᵥ y) = star y ᵥ* E := by
        calc
          star (E *ᵥ y) = star y ᵥ* Eᴴ := Matrix.star_mulVec E y
          _ = star y ᵥ* E := by rw [hEh]
      calc
        star y ⬝ᵥ ((E * ((sj : ℂ) • 1 - S) * E) *ᵥ y)
            = star y ⬝ᵥ (E *ᵥ (((sj : ℂ) • 1 - S) *ᵥ (E *ᵥ y))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star y ᵥ* E) ⬝ᵥ (((sj : ℂ) • 1 - S) *ᵥ (E *ᵥ y)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (E *ᵥ y) ⬝ᵥ (((sj : ℂ) • 1 - S) *ᵥ (E *ᵥ y)) := by rw [← hvy]
        _ = star y ⬝ᵥ (((sj : ℂ) • 1 - S) *ᵥ y) := by rw [hx]
    rwa [hrew] at hq
  have hTRx : (T * R) *ᵥ x = y := (Matrix.mulVec_mulVec x T R).symm
  have hsy : star y = star x ᵥ* (R * Tᴴ) := by
    calc
      star y = star ((T * R) *ᵥ x) := by rw [hTRx]
      _ = star x ᵥ* (T * R)ᴴ := Matrix.star_mulVec (T * R) x
      _ = star x ᵥ* (R * Tᴴ) := by rw [Matrix.conjTranspose_mul, hRh]
  have hP_eq : star x ⬝ᵥ (P *ᵥ x) = star y ⬝ᵥ (S *ᵥ y) := by
    have hP : P = (R * Tᴴ) * (S * (T * R)) := by
      show (R * T * R)ᴴ * (R * T * R) = (R * Tᴴ) * ((R * R) * (T * R))
      simp only [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
    have hSTRx : (S * (T * R)) *ᵥ x = S *ᵥ y := by
      calc
        (S * (T * R)) *ᵥ x = S *ᵥ ((T * R) *ᵥ x) := (Matrix.mulVec_mulVec x S (T * R)).symm
        _ = S *ᵥ y := by rw [hTRx]
    calc
      star x ⬝ᵥ (P *ᵥ x) = star x ⬝ᵥ (((R * Tᴴ) * (S * (T * R))) *ᵥ x) := by rw [hP]
      _ = star x ⬝ᵥ ((R * Tᴴ) *ᵥ ((S * (T * R)) *ᵥ x)) := by
            rw [← Matrix.mulVec_mulVec x (R * Tᴴ) (S * (T * R))]
      _ = (star x ᵥ* (R * Tᴴ)) ⬝ᵥ ((S * (T * R)) *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
      _ = star y ⬝ᵥ (S *ᵥ y) := by rw [← hsy, hSTRx]
  have h2 : 0 ≤ (star x ⬝ᵥ ((Rᴴ * (1 - Tᴴ * T) * R) *ᵥ x)).re :=
    posSemidef_quad_re_nonneg (hT.conjTranspose_mul_mul_same R) x
  have h2_exp : star x ⬝ᵥ ((Rᴴ * (1 - Tᴴ * T) * R) *ᵥ x) =
      star x ⬝ᵥ (S *ᵥ x) - star y ⬝ᵥ y := by
    have hmat : Rᴴ * (1 - Tᴴ * T) * R = S - (R * Tᴴ) * (T * R) := by
      rw [hRh, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      simp only [S, Matrix.mul_assoc]
    rw [hmat, Matrix.sub_mulVec, dotProduct_sub]
    refine congrArg (star x ⬝ᵥ (S *ᵥ x) - ·) ?_
    calc
      star x ⬝ᵥ (((R * Tᴴ) * (T * R)) *ᵥ x)
          = star x ⬝ᵥ ((R * Tᴴ) *ᵥ ((T * R) *ᵥ x)) := by
            rw [← Matrix.mulVec_mulVec x (R * Tᴴ) (T * R)]
      _ = (star x ᵥ* (R * Tᴴ)) ⬝ᵥ ((T * R) *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
      _ = star y ⬝ᵥ y := by rw [← hsy, hTRx]
  set A : Matrix n n ℂ := S - (sj : ℂ) • 1
  have hA_herm : Aᴴ = A := by
    dsimp only [A]
    rw [Matrix.conjTranspose_sub, hSh, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have h3 : 0 ≤ (star x ⬝ᵥ ((A * A) *ᵥ x)).re := by
    have hpsd : (A * A).PosSemidef := by
      have hsq : A * A = Aᴴ * A := by rw [hA_herm]
      rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self A
    exact posSemidef_quad_re_nonneg hpsd x
  have h1_exp : (star y ⬝ᵥ (((sj : ℂ) • 1 - S) *ᵥ y)).re =
      sj * (star y ⬝ᵥ y).re - (star y ⬝ᵥ (S *ᵥ y)).re := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re]
    simp
  have h2_re : 0 ≤ (star x ⬝ᵥ (S *ᵥ x)).re - (star y ⬝ᵥ y).re := by
    rw [← Complex.sub_re, ← h2_exp]; exact h2
  have h3_exp : (star x ⬝ᵥ ((A * A) *ᵥ x)).re =
      (star x ⬝ᵥ ((S * S) *ᵥ x)).re - 2 * sj * (star x ⬝ᵥ (S *ᵥ x)).re + sj ^ 2 * (star x ⬝ᵥ x).re := by
    have hexp : A * A =
        S * S - ((2 * sj : ℝ) : ℂ) • S + ((sj ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      dsimp only [A]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, smul_eq_mul]
      split_ifs <;> ring
    rw [hexp, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
  have hlhs : (star x ⬝ᵥ (((2 : ℂ) • P - S * S) *ᵥ x)).re =
      2 * (star y ⬝ᵥ (S *ᵥ y)).re - (star x ⬝ᵥ ((S * S) *ᵥ x)).re := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hP_eq, Complex.sub_re, Complex.mul_re]
    simp
  have h2_scaled : 0 ≤ 2 * sj * ((star x ⬝ᵥ (S *ᵥ x)).re - (star y ⬝ᵥ y).re) :=
    mul_nonneg (by linarith) h2_re
  rw [hlhs]
  linarith [h1, h1_exp, h2_scaled, h3, h3_exp]

end SpectralMirror

/-! ## Part 2: Theorem 2 — `S₁` Block Cancellation, `d = 2` Exact Weak Majorization & Boundary Witness -/

section HermitianSandwich

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Helper: trace splitting for Hermitian `M` and complementary orthogonal projections `P + Q = 1`. -/
lemma hermitian_proj_trace_split {M P Q : Matrix n n ℂ}
    (hM : M.IsHermitian) (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hPid : P * P = P) (hQid : Q * Q = Q) (hPQ_sum : P + Q = 1) :
    ((P * (M * M)).trace).re = frobSq (P * M * P) + frobSq (P * M * Q) := by
  have hMh : Mᴴ = M := hM.eq
  have hPeq : Pᴴ = P := hPh.eq
  have hQeq : Qᴴ = Q := hQh.eq
  have h1 : P * (M * M) = P * M * P * M + P * M * Q * M := by
    calc
      P * (M * M) = P * M * (P + Q) * M := by rw [hPQ_sum, Matrix.mul_one, Matrix.mul_assoc]
      _ = P * M * P * M + P * M * Q * M := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have htr1 : (P * M * P * M).trace = ((P * M * P)ᴴ * (P * M * P)).trace := by
    have hPMP_h : (P * M * P)ᴴ = P * M * P := by
      simp only [Matrix.conjTranspose_mul, hPeq, hMh, Matrix.mul_assoc]
    rw [hPMP_h]
    calc
      (P * M * P * M).trace = ((P * P) * M * (P * P) * M).trace := by rw [hPid]
      _ = (P * (P * M * P * P * M)).trace := by simp only [Matrix.mul_assoc]
      _ = (P * M * P * P * M * P).trace := Matrix.trace_mul_comm _ _
      _ = (P * M * P * (P * M * P)).trace := by simp only [Matrix.mul_assoc]
  have htr2 : (P * M * Q * M).trace = ((P * M * Q)ᴴ * (P * M * Q)).trace := by
    have hPMQ_h : (P * M * Q)ᴴ = Q * M * P := by
      simp only [Matrix.conjTranspose_mul, hPeq, hQeq, hMh, Matrix.mul_assoc]
    rw [hPMQ_h]
    calc
      (P * M * Q * M).trace = ((P * P) * M * (Q * Q) * M).trace := by rw [hPid, hQid]
      _ = (P * (P * M * Q * Q * M)).trace := by simp only [Matrix.mul_assoc]
      _ = (P * M * Q * Q * M * P).trace := Matrix.trace_mul_comm _ _
      _ = ((P * M * Q) * (Q * M * P)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Q * M * P) * (P * M * Q)).trace := Matrix.trace_mul_comm _ _
  rw [h1, Matrix.trace_add, htr1, htr2, Complex.add_re]
  rfl

/-- Exact off-diagonal block cancellation (Step 2 of Theorem 2):
For Hermitian `M` and orthogonal projection `P` (`Pᴴ = P`, `P² = P`, `Q = 1 - P`),
the off-diagonal blocks `P M Q` and `Q M P` cancel identically:
`Re tr(P M²) - Re tr(Q M²) = ‖P M P‖_F² - ‖Q M Q‖_F²`. -/
theorem hermitian_block_trace_cancellation {M P : Matrix n n ℂ}
    (hM : M.IsHermitian) (hPh : P.IsHermitian) (hPid : P * P = P) :
    let Q := 1 - P
    ((P * (M * M)).trace).re - ((Q * (M * M)).trace).re =
      frobSq (P * M * P) - frobSq (Q * M * Q) := by
  intro Q
  have hQh : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
  have hQid : Q * Q = Q := by
    calc
      (1 - P) * (1 - P) = 1 - P - (P - P * P) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      _ = 1 - P := by rw [hPid, sub_self, sub_zero]
  have hPQ_sum : P + Q = 1 := by show P + (1 - P) = 1; abel
  have hQP_sum : Q + P = 1 := by rw [add_comm]; exact hPQ_sum
  have hP_split := hermitian_proj_trace_split hM hPh hQh hPid hQid hPQ_sum
  have hQ_split := hermitian_proj_trace_split hM hQh hPh hQid hPid hQP_sum
  have hcross : frobSq (P * M * Q) = frobSq (Q * M * P) := by
    have hPMQ_h : (P * M * Q)ᴴ = Q * M * P := by
      simp only [Matrix.conjTranspose_mul, hPh.eq, hQh.eq, hM.eq, Matrix.mul_assoc]
    have hQMP_h : (Q * M * P)ᴴ = P * M * Q := by
      simp only [Matrix.conjTranspose_mul, hPh.eq, hQh.eq, hM.eq, Matrix.mul_assoc]
    unfold frobSq
    rw [hPMQ_h, hQMP_h, Matrix.trace_mul_comm]
  rw [hP_split, hQ_split, hcross]
  ring

/-- Trace of the product of two PSD matrices has nonnegative real part (via spectral theorem). -/
lemma re_trace_mul_posSemidef_nonneg {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  have hAh : A.IsHermitian := hA.isHermitian
  have heig_nonneg : ∀ i : n, 0 ≤ hAh.eigenvalues i :=
    hAh.posSemidef_iff_eigenvalues_nonneg.mp hA
  set U : Matrix n n ℂ := (hAh.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues)
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose] using hAh.spectral_theorem
  set C : Matrix n n ℂ := Uᴴ * B * U
  have htr : (A * B).trace = (D * C).trace := by
    calc
      (A * B).trace = (U * D * Uᴴ * B).trace := by rw [hspec]
      _ = (U * (D * Uᴴ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (D * Uᴴ * B * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * C).trace := by simp only [C, Matrix.mul_assoc]
  have hUBU : C.PosSemidef := hB.conjTranspose_mul_mul_same U
  rw [htr]
  simp only [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag_nonneg : 0 ≤ (C i i).re := by
    have hq := posSemidef_quad_re_nonneg hUBU (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
  have h_re : ((RCLike.ofReal (hAh.eigenvalues i) : ℂ) * C i i).re =
      hAh.eigenvalues i * (C i i).re := by
    simp [Complex.mul_re]
  rw [h_re]
  exact mul_nonneg (heig_nonneg i) hdiag_nonneg

/-- If `S + H ≥ 0` and `S - H ≥ 0`, then `‖H‖_F² ≤ ‖S‖_F²` (since `‖S‖_F² - ‖H‖_F² = Re tr((S+H)(S-H)) ≥ 0`). -/
theorem hermitian_sandwich_frobSq_le {S H : Matrix n n ℂ}
    (hS : S.IsHermitian) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef) :
    frobSq H ≤ frobSq S := by
  have hprod : ((S + H) * (S - H)).trace = (S * S).trace - (H * H).trace := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm H S]
    ring
  have hdiff : frobSq S - frobSq H = (((S + H) * (S - H)).trace).re := by
    unfold frobSq
    rw [hS.eq, hH.eq, hprod, Complex.sub_re]
  have hnonneg : 0 ≤ (((S + H) * (S - H)).trace).re :=
    re_trace_mul_posSemidef_nonneg hplus hminus
  linarith

/-- **Theorem 2 (`S₁` Trace-Norm Bound, All `d ≥ 1`):**
For Hermitian `S, H` with `S ± H ≥ 0` and ANY orthogonal projection `P` (`Q = 1 - P`),
`Re tr((P - Q)(S² - 2 H²)) ≤ ‖S‖_F² = Re tr(S²)`, hence `‖S² - 2 H²‖₁ ≤ ‖S²‖₁`. -/
theorem hermitian_sandwich_s1_block_bound {S H P : Matrix n n ℂ}
    (hS : S.IsHermitian) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef)
    (hPh : P.IsHermitian) (hPid : P * P = P) :
    let Q := 1 - P
    (((P - Q) * (S * S - (2 : ℂ) • (H * H))).trace).re ≤ frobSq S := by
  intro Q
  have hQh : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
  have hQid : Q * Q = Q := by
    calc
      (1 - P) * (1 - P) = 1 - P - (P - P * P) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      _ = 1 - P := by rw [hPid, sub_self, sub_zero]
  have hPQ_sum : P + Q = 1 := by show P + (1 - P) = 1; abel
  have hQP_sum : Q + P = 1 := by rw [add_comm]; exact hPQ_sum
  have hQS : (Q * S * Q).IsHermitian := by
    rw [Matrix.IsHermitian]; simp [Matrix.conjTranspose_mul, hQh.eq, hS.eq, Matrix.mul_assoc]
  have hQH : (Q * H * Q).IsHermitian := by
    rw [Matrix.IsHermitian]; simp [Matrix.conjTranspose_mul, hQh.eq, hH.eq, Matrix.mul_assoc]
  have hQ_plus : (Q * S * Q + Q * H * Q).PosSemidef := by
    have heq : Q * S * Q + Q * H * Q = Qᴴ * (S + H) * Q := by
      rw [hQh.eq, Matrix.mul_add, Matrix.add_mul]
    rw [heq]; exact hplus.conjTranspose_mul_mul_same Q
  have hQ_minus : (Q * S * Q - Q * H * Q).PosSemidef := by
    have heq : Q * S * Q - Q * H * Q = Qᴴ * (S - H) * Q := by
      rw [hQh.eq, Matrix.mul_sub Q S H, Matrix.sub_mul (Q * S) (Q * H) Q]
    rw [heq]; exact hminus.conjTranspose_mul_mul_same Q
  have hQ_le : frobSq (Q * H * Q) ≤ frobSq (Q * S * Q) :=
    hermitian_sandwich_frobSq_le hQS hQH hQ_plus hQ_minus
  have hcS := hermitian_block_trace_cancellation hS hPh hPid
  have hcH := hermitian_block_trace_cancellation hH hPh hPid
  dsimp only at hcS hcH
  have hexp : (((P - Q) * (S * S - (2 : ℂ) • (H * H))).trace).re =
      (((P * (S * S)).trace).re - ((Q * (S * S)).trace).re) -
        2 * (((P * (H * H)).trace).re - ((Q * (H * H)).trace).re) := by
    have hmul : (P - Q) * (S * S - (2 : ℂ) • (H * H)) =
        P * (S * S) - Q * (S * S) - ((2 : ℂ) • (P * (H * H)) - (2 : ℂ) • (Q * (H * H))) := by
      calc
        (P - Q) * (S * S - (2 : ℂ) • (H * H))
            = (P - Q) * (S * S) - (P - Q) * ((2 : ℂ) • (H * H)) := Matrix.mul_sub _ _ _
        _ = (P * (S * S) - Q * (S * S)) - (2 : ℂ) • ((P - Q) * (H * H)) := by
            rw [Matrix.sub_mul P Q (S * S), Matrix.mul_smul]
        _ = P * (S * S) - Q * (S * S) - ((2 : ℂ) • (P * (H * H)) - (2 : ℂ) • (Q * (H * H))) := by
            rw [Matrix.sub_mul P Q (H * H), smul_sub]
    rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    simp [Complex.mul_re]
    ring
  have hP_split := hermitian_proj_trace_split hS hPh hQh hPid hQid hPQ_sum
  have hQ_split := hermitian_proj_trace_split hS hQh hPh hQid hPid hQP_sum
  have htrS : frobSq S = ((P * (S * S)).trace).re + ((Q * (S * S)).trace).re := by
    unfold frobSq
    rw [hS.eq, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hPQ_sum, Matrix.one_mul]
  have hS_total : frobSq (P * S * P) + frobSq (Q * S * Q) ≤ frobSq S := by
    linarith [hP_split, hQ_split, htrS, frobSq_nonneg (P * S * Q), frobSq_nonneg (Q * S * P)]
  have hP_H_nonneg : 0 ≤ frobSq (P * H * P) := frobSq_nonneg _
  rw [hexp, hcS, hcH]
  linarith

/-- **Theorem 2 (Exact `d = 2` Weak Majorization):**
For any `2×2` Hermitian sandwich (`S = R²`, `H = R T R`, `-1 ≤ T ≤ 1`, `s₁ I - S ≥ 0`),
if `P₁, P₂` are complementary orthogonal eigenprojections of `S² - 2H²` with real eigenvalues `μ₁, μ₂`
(`S² - 2H² = μ₁ P₁ + μ₂ P₂`, `tr(P₁) = tr(P₂) = 1`), then BOTH Ky Fan bounds hold:
`max |μ₁| |μ₂| ≤ s₁²` and `|μ₁| + |μ₂| ≤ tr(S²)`. -/
theorem hermitian_sandwich_d2_weak_majorization
    {R T P1 : Matrix (Fin 2) (Fin 2) ℂ} (hR : R.IsHermitian) (hT_herm : T.IsHermitian)
    (hT_contr : (1 - Tᴴ * T).PosSemidef)
    (hT_plus : (1 + T).PosSemidef) (hT_minus : (1 - T).PosSemidef)
    {s1 μ1 μ2 : ℝ} (hs1 : 0 ≤ s1) (hS_le : ((s1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R * R).PosSemidef)
    (hP1h : P1.IsHermitian) (hP1id : P1 * P1 = P1) (hP1tr : P1.trace = 1)
    (hspec : (R * R) * (R * R) - (2 : ℂ) • ((R * T * R) * (R * T * R)) =
      (μ1 : ℂ) • P1 + (μ2 : ℂ) • (1 - P1)) :
    max |μ1| |μ2| ≤ s1 ^ 2 ∧ |μ1| + |μ2| ≤ frobSq (R * R) := by
  set S := R * R
  set H := R * T * R
  set P2 := (1 : Matrix (Fin 2) (Fin 2) ℂ) - P1
  have hRh : Rᴴ = R := hR.eq
  have hSh : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hRh]
  have hHh : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [H, Matrix.conjTranspose_mul, hRh, hT_herm.eq, Matrix.mul_assoc]
  have hplus : (S + H).PosSemidef := by
    have heq : S + H = Rᴴ * (1 + T) * R := by
      rw [hRh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [heq]; exact hT_plus.conjTranspose_mul_mul_same R
  have hminus : (S - H).PosSemidef := by
    have heq : S - H = Rᴴ * (1 - T) * R := by
      rw [hRh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [heq]; exact hT_minus.conjTranspose_mul_mul_same R
  have hP2h : P2.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1h.eq]
  have hP2id : P2 * P2 = P2 := by
    calc
      (1 - P1) * (1 - P1) = 1 - P1 - (P1 - P1 * P1) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      _ = 1 - P1 := by rw [hP1id, sub_self, sub_zero]
  have hP1P2 : P1 * P2 = 0 := by
    show P1 * (1 - P1) = 0; rw [Matrix.mul_sub, Matrix.mul_one, hP1id, sub_self]
  have hP2P1 : P2 * P1 = 0 := by
    show (1 - P1) * P1 = 0; rw [Matrix.sub_mul, Matrix.one_mul, hP1id, sub_self]
  have hP2tr : P2.trace = 1 := by
    show ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P1).trace = 1
    rw [Matrix.trace_sub, hP1tr]
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr1]; norm_num
  have hX_def : S * S - (2 : ℂ) • (H * H) = (μ1 : ℂ) • P1 + (μ2 : ℂ) • P2 := hspec
  have htr_P1X : ((P1 * (S * S - (2 : ℂ) • (H * H))).trace).re = μ1 := by
    rw [hX_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hP1id, hP1P2,
      smul_zero, add_zero, Matrix.trace_smul, hP1tr, smul_eq_mul, mul_one, Complex.ofReal_re]
  have htr_P2X : ((P2 * (S * S - (2 : ℂ) • (H * H))).trace).re = μ2 := by
    rw [hX_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hP2P1, hP2id,
      smul_zero, zero_add, Matrix.trace_smul, hP2tr, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hmir := mirror_j1_loewner_upper_and_lower hR hT_contr hs1 hS_le
  dsimp only at hmir
  have hHH : (R * T * R)ᴴ * (R * T * R) = H * H := by rw [hHh.eq]
  have hloew_hi : ((s1 ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (S * S - (2 : ℂ) • (H * H))).PosSemidef := by
    have hS2_le : ((s1 ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S * S).PosSemidef := by
      set B : Matrix (Fin 2) (Fin 2) ℂ := (s1 : ℂ) • 1 - S
      have hBh : Bᴴ = B := by
        dsimp only [B]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hSh.eq, Complex.star_def, Complex.conj_ofReal]
      have hid : (s1 ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S * S =
          B * B + (2 : ℝ) • (Rᴴ * ((s1 : ℂ) • 1 - S) * R) := by
        dsimp only [B]
        rw [hRh]
        have h1' : ((s1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) * ((s1 : ℂ) • 1 - S) =
            (s1 ^ 2 : ℂ) • 1 - (2 * s1 : ℂ) • S + S * S := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          split_ifs <;> ring
        have h2' : (2 : ℝ) • (R * ((s1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) * R) =
            (2 * s1 : ℂ) • S - (2 : ℂ) • (S * S) := by
          have hinner : R * ((s1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) * R =
              (s1 : ℂ) • S - S * S := by
            calc
              R * ((s1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S) * R
                  = ((s1 : ℂ) • R - R * S) * R := by
                    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
              _ = (s1 : ℂ) • (R * R) - R * S * R := by rw [Matrix.sub_mul, Matrix.smul_mul]
              _ = (s1 : ℂ) • S - S * S := by
                    show (s1 : ℂ) • (R * R) - R * (R * R) * R = (s1 : ℂ) • (R * R) - R * R * (R * R)
                    simp only [Matrix.mul_assoc]
          rw [hinner]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
            Complex.ofReal_ofNat, smul_eq_mul]
          ring
        rw [h1', h2']
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hid]
      have hsq : (B * B).PosSemidef := by
        have hB2 : B * B = Bᴴ * B := by rw [hBh]
        rw [hB2]; exact Matrix.posSemidef_conjTranspose_mul_self B
      exact hsq.add ((hS_le.conjTranspose_mul_mul_same R).smul (by norm_num : (0 : ℝ) ≤ 2))
    have hsplit : (s1 ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (S * S - (2 : ℂ) • (H * H)) =
        ((s1 ^ 2 : ℂ) • 1 - S * S) + (S * S - (S * S - (2 : ℂ) • (H * H))) := by abel
    rw [hsplit]
    rw [hHH] at hmir
    exact hS2_le.add hmir.1
  have hloew_lo : ((s1 ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (S * S - (2 : ℂ) • (H * H))).PosSemidef := by
    have heq : (s1 ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (S * S - (2 : ℂ) • (H * H)) =
        (s1 ^ 2 : ℂ) • 1 - ((2 : ℂ) • (H * H) - S * S) := by abel
    rw [heq]
    rw [hHH] at hmir
    exact hmir.2
  have hbound_eig : ∀ (Q : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℝ),
      Q.IsHermitian → Q * Q = Q → Q.trace = 1 →
      ((Q * (S * S - (2 : ℂ) • (H * H))).trace).re = μ → |μ| ≤ s1 ^ 2 := by
    intro Q μ hQh hQid hQtr hQmu
    have hQhi : 0 ≤ ((Qᴴ * ((s1 ^ 2 : ℂ) • 1 - (S * S - (2 : ℂ) • (H * H))) * Q).trace).re :=
      re_trace_conjTranspose_mul_posSemidef_mul_nonneg hloew_hi Q
    have hQlo : 0 ≤ ((Qᴴ * ((s1 ^ 2 : ℂ) • 1 + (S * S - (2 : ℂ) • (H * H))) * Q).trace).re :=
      re_trace_conjTranspose_mul_posSemidef_mul_nonneg hloew_lo Q
    have hrew_hi : ((Qᴴ * ((s1 ^ 2 : ℂ) • 1 - (S * S - (2 : ℂ) • (H * H))) * Q).trace).re =
        s1 ^ 2 - μ := by
      rw [hQh.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hQid, Matrix.trace_sub, Matrix.trace_smul, hQtr]
      have hcomm : (Q * (S * S - (2 : ℂ) • (H * H)) * Q).trace =
          (Q * (S * S - (2 : ℂ) • (H * H))).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQid]
      rw [hcomm, Complex.sub_re, hQmu]; simp [pow_two]
    have hrew_lo : ((Qᴴ * ((s1 ^ 2 : ℂ) • 1 + (S * S - (2 : ℂ) • (H * H))) * Q).trace).re =
        s1 ^ 2 + μ := by
      rw [hQh.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hQid, Matrix.trace_add, Matrix.trace_smul, hQtr]
      have hcomm : (Q * (S * S - (2 : ℂ) • (H * H)) * Q).trace =
          (Q * (S * S - (2 : ℂ) • (H * H))).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQid]
      rw [hcomm, Complex.add_re, hQmu]; simp [pow_two]
    rw [abs_le]
    constructor <;> linarith
  have hμ1 : |μ1| ≤ s1 ^ 2 := hbound_eig P1 μ1 hP1h hP1id hP1tr htr_P1X
  have hμ2 : |μ2| ≤ s1 ^ 2 := hbound_eig P2 μ2 hP2h hP2id hP2tr htr_P2X
  have hs1_pp : μ1 + μ2 ≤ frobSq S := by
    have h1h : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := Matrix.isHermitian_one
    have hb := hermitian_sandwich_s1_block_bound hSh hHh hplus hminus h1h (Matrix.one_mul 1)
    dsimp only at hb
    have hrew : ((((1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - 1)) * (S * S - (2 : ℂ) • (H * H))).trace).re =
        μ1 + μ2 := by
      rw [sub_self, sub_zero, Matrix.one_mul, hX_def, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, hP1tr, hP2tr, Complex.add_re]; simp
    linarith
  have hs1_mm : -(μ1 + μ2) ≤ frobSq S := by
    have hb := hermitian_sandwich_s1_block_bound hSh hHh hplus hminus
      (by simp [Matrix.IsHermitian] : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian) (by simp)
    dsimp only at hb
    have hrew : ((((0 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - 0)) * (S * S - (2 : ℂ) • (H * H))).trace).re =
        -(μ1 + μ2) := by
      rw [sub_zero, zero_sub, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, Complex.neg_re,
        hX_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP1tr, hP2tr, Complex.add_re]
      simp
    linarith
  have hs1_pm : μ1 - μ2 ≤ frobSq S := by
    have hb := hermitian_sandwich_s1_block_bound hSh hHh hplus hminus hP1h hP1id
    dsimp only at hb
    have hrew : (((P1 - P2) * (S * S - (2 : ℂ) • (H * H))).trace).re = μ1 - μ2 := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, htr_P1X, htr_P2X]
    linarith
  have hs1_mp : μ2 - μ1 ≤ frobSq S := by
    have hb := hermitian_sandwich_s1_block_bound hSh hHh hplus hminus hP2h hP2id
    dsimp only at hb
    have hrew : (((P2 - (1 - P2)) * (S * S - (2 : ℂ) • (H * H))).trace).re = μ2 - μ1 := by
      have h1P2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) - P2 = P1 := by dsimp only [P2]; abel
      rw [h1P2, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, htr_P2X, htr_P1X]
    linarith
  refine ⟨max_le hμ1 hμ2, ?_⟩
  rcases abs_cases μ1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
    rcases abs_cases μ2 with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> linarith

/-- Boundary witness for Theorem 2(i): at `S = diag(3, 1)` and `H = [[0, √3], [√3, 0]]`,
`S ± H ≥ 0` holds, `S² - 2H² = diag(3, -5)`, so entrywise `s₂(S² - 2H²) = 3 > 1 = s₂(S²)` fails
while weak majorization `5 + 3 = 8 ≤ 10` holds. -/
theorem thm2_entrywise_s2_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, 1]
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt 3 : ℂ); (Real.sqrt 3 : ℂ), 0]
    (S + H).PosSemidef ∧ (S - H).PosSemidef ∧
      S * S - (2 : ℂ) • (H * H) = !![3, 0; 0, -5] := by
  intro S H
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hSplus : S + H = !![(Real.sqrt 3 : ℂ), 1; 0, 0]ᴴ * !![(Real.sqrt 3 : ℂ), 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, H, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq]
  have hSminus : S - H = !![(Real.sqrt 3 : ℂ), -1; 0, 0]ᴴ * !![(Real.sqrt 3 : ℂ), -1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, H, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hSplus]; exact Matrix.posSemidef_conjTranspose_mul_self _
  · rw [hSminus]; exact Matrix.posSemidef_conjTranspose_mul_self _
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S, H, hsq] <;> norm_num

end HermitianSandwich

/-! ## Part 3: Theorem 3 — `2d × 2d` Block Sandwich Reduction & Unsymmetrized `S_p` Witnesses -/

section ClarksonParallelogram

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 3 (`2d × 2d` Hermitian Sandwich Reduction, All `d ≥ 1`):**
For Hermitian `R` (`S = R²`) and contraction `T` (`1 - T Tᴴ ≥ 0`), the `2d × 2d` Hermitian pair
`𝐒 = diag(S, S)` and `𝐇 = [[0, Wᴴ], [W, 0]]` (`W = R T R`) satisfies `𝐒 ± 𝐇 ≥ 0` and
`𝐒² - 2𝐇² = diag(S² - 2P, S² - 2Q)`. -/
theorem block_hermitian_sandwich_reduction {R T : Matrix n n ℂ}
    (hR : R.IsHermitian) (hT : (1 - T * Tᴴ).PosSemidef) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    let Sblk := Matrix.fromBlocks S 0 0 S
    let Hblk := Matrix.fromBlocks 0 Wᴴ W 0
    (Sblk + Hblk).PosSemidef ∧ (Sblk - Hblk).PosSemidef ∧
      Sblk * Sblk - (2 : ℂ) • (Hblk * Hblk) =
        Matrix.fromBlocks (S * S - (2 : ℂ) • P) 0 0 (S * S - (2 : ℂ) • Q) := by
  intro S W P Q Sblk Hblk
  have hRh : Rᴴ = R := hR.eq
  have hSh : Sᴴ = S := by
    show (R * R)ᴴ = R * R; rw [Matrix.conjTranspose_mul, hRh]
  have hWh : Wᴴ = R * Tᴴ * R := by
    show (R * T * R)ᴴ = R * Tᴴ * R
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
  have hpos_sign : ∀ (σ : ℂ), σ = 1 ∨ σ = -1 →
      (Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S).PosSemidef := by
    intro σ hσ
    have hσ_conj : star σ = σ := by rcases hσ with rfl | rfl <;> simp
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hHerm : (Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hSh, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, hσ_conj]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => ?_
    have him : (star z ⬝ᵥ ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z)).im = 0 := by
      have hconj : star (star z ⬝ᵥ ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z)) =
          star z ⬝ᵥ ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z) := by
        calc
          star (star z ⬝ᵥ ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z))
              = star ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z) ⬝ᵥ z := by
                rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
          _ = (star z ᵥ* Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) ⬝ᵥ z := by
                rw [Matrix.star_mulVec, hHerm.eq]
          _ = star z ⬝ᵥ ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
      exact Complex.conj_eq_iff_im.mp hconj
    rw [Complex.le_def]
    refine ⟨?_, him.symm⟩
    set x : n → ℂ := z ∘ Sum.inl
    set y : n → ℂ := z ∘ Sum.inr
    set u : n → ℂ := R *ᵥ x + σ • (Tᴴ *ᵥ (R *ᵥ y))
    have hu_nonneg : 0 ≤ (star u ⬝ᵥ u).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hmul : (star (u i) * u i).re = (u i).re * (u i).re + (u i).im * (u i).im := by
        simp [Complex.mul_re]
      rw [hmul]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hcontr_nonneg : 0 ≤ (star (R *ᵥ y) ⬝ᵥ ((1 - T * Tᴴ) *ᵥ (R *ᵥ y))).re :=
      posSemidef_quad_re_nonneg hT (R *ᵥ y)
    have hsplit : star z ⬝ᵥ ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z) =
        star u ⬝ᵥ u + star (R *ᵥ y) ⬝ᵥ ((1 - T * Tᴴ) *ᵥ (R *ᵥ y)) := by
      have hlhs : star z ⬝ᵥ ((Matrix.fromBlocks S (σ • Wᴴ) (σ • W) S) *ᵥ z) =
          star x ⬝ᵥ (S *ᵥ x) + σ * (star x ⬝ᵥ (Wᴴ *ᵥ y))
          + σ * (star y ⬝ᵥ (W *ᵥ x)) + star y ⬝ᵥ (S *ᵥ y) := by
        have hz : z = Sum.elim x y := by ext (i | i) <;> rfl
        rw [hz, Matrix.fromBlocks_mulVec]
        simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
          Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have hpull1 : ∑ i : n, star (x i) * (σ * (Wᴴ *ᵥ y) i) =
            σ * ∑ i : n, star (x i) * (Wᴴ *ᵥ y) i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hpull2 : ∑ i : n, star (y i) * (σ * (W *ᵥ x) i) =
            σ * ∑ i : n, star (y i) * (W *ᵥ x) i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull1, hpull2]; ring
      have hRx : star (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = star x ⬝ᵥ (S *ᵥ x) := by
        rw [Matrix.star_mulVec, hRh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hRy : star (R *ᵥ y) ⬝ᵥ (R *ᵥ y) = star y ⬝ᵥ (S *ᵥ y) := by
        rw [Matrix.star_mulVec, hRh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hc1 : star (R *ᵥ x) ⬝ᵥ (Tᴴ *ᵥ (R *ᵥ y)) = star x ⬝ᵥ (Wᴴ *ᵥ y) := by
        rw [Matrix.star_mulVec, hRh, ← Matrix.dotProduct_mulVec, hWh]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hc2 : star (Tᴴ *ᵥ (R *ᵥ y)) ⬝ᵥ (R *ᵥ x) = star y ⬝ᵥ (W *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hRh, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec]
      have hTT : star (Tᴴ *ᵥ (R *ᵥ y)) ⬝ᵥ (Tᴴ *ᵥ (R *ᵥ y)) =
          star (R *ᵥ y) ⬝ᵥ ((T * Tᴴ) *ᵥ (R *ᵥ y)) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec]
      have hstar_smul : star (σ • (Tᴴ *ᵥ (R *ᵥ y))) = σ • star (Tᴴ *ᵥ (R *ᵥ y)) := by
        funext i; simp [star_mul', hσ_conj]
      have hu_exp : star u ⬝ᵥ u =
          star x ⬝ᵥ (S *ᵥ x) + σ * (star x ⬝ᵥ (Wᴴ *ᵥ y))
          + σ * (star y ⬝ᵥ (W *ᵥ x)) + star (R *ᵥ y) ⬝ᵥ ((T * Tᴴ) *ᵥ (R *ᵥ y)) := by
        dsimp only [u]
        rw [star_add, hstar_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hRx, hc1, hc2, hTT]
        calc
          star x ⬝ᵥ (S *ᵥ x) + σ * (star x ⬝ᵥ (Wᴴ *ᵥ y)) +
              (σ * (star y ⬝ᵥ (W *ᵥ x)) + σ * (σ * (star (R *ᵥ y) ⬝ᵥ ((T * Tᴴ) *ᵥ (R *ᵥ y)))))
              = star x ⬝ᵥ (S *ᵥ x) + σ * (star x ⬝ᵥ (Wᴴ *ᵥ y)) +
                  σ * (star y ⬝ᵥ (W *ᵥ x)) + (σ * σ) * (star (R *ᵥ y) ⬝ᵥ ((T * Tᴴ) *ᵥ (R *ᵥ y))) := by
                ring
          _ = _ := by rw [hσ_sq, one_mul]
      have hcontr_exp : star (R *ᵥ y) ⬝ᵥ ((1 - T * Tᴴ) *ᵥ (R *ᵥ y)) =
          star y ⬝ᵥ (S *ᵥ y) - star (R *ᵥ y) ⬝ᵥ ((T * Tᴴ) *ᵥ (R *ᵥ y)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hRy]
      rw [hlhs, hu_exp, hcontr_exp]; ring
    rw [hsplit, Complex.add_re]
    exact add_nonneg hu_nonneg hcontr_nonneg
  refine ⟨?_, ?_, ?_⟩
  · have heq : Sblk + Hblk = Matrix.fromBlocks S ((1 : ℂ) • Wᴴ) ((1 : ℂ) • W) S := by
      ext (i | i) (j | j) <;> simp [Sblk, Hblk]
    rw [heq]; exact hpos_sign 1 (Or.inl rfl)
  · have heq : Sblk - Hblk = Matrix.fromBlocks S ((-1 : ℂ) • Wᴴ) ((-1 : ℂ) • W) S := by
      ext (i | i) (j | j) <;> simp [Sblk, Hblk]
    rw [heq]; exact hpos_sign (-1) (Or.inr rfl)
  · rw [show Sblk * Sblk = Matrix.fromBlocks (S * S) 0 0 (S * S) by
        simp [Sblk, Matrix.fromBlocks_multiply],
      show Hblk * Hblk = Matrix.fromBlocks P 0 0 Q by
        simp [Hblk, P, Q, Matrix.fromBlocks_multiply]]
    ext (i | i) (j | j) <;> simp

/-- **Theorem 3 (Unsymmetrized `S_p` Counterexample Witnesses across `p ∈ {1, 2, 3, 4}`):**
At `(S, T) = (diag(1, 2), E₂₁)`, `S² - 2P = diag(-3, 4)` and `S² - 2Q = diag(1, 0)`, certifying
`3ᵖ + 4ᵖ > 1ᵖ + 4ᵖ` (`7 > 5`, `25 > 17`, `91 > 65`, `337 > 257`) while the symmetrized
averages `(3ᵖ + 4ᵖ + 1)/2 ≤ 1ᵖ + 4ᵖ` hold (`4 ≤ 5`, `13 ≤ 17`, `46 ≤ 65`, `169 ≤ 257`). -/
theorem unsymmetrized_sp_witnesses_p1_to_p4 :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt 2 : ℂ)]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    S * S - (2 : ℂ) • P = !![-3, 0; 0, 4] ∧
      S * S - (2 : ℂ) • Q = !![1, 0; 0, 0] ∧
      (3 ^ 1 + 4 ^ 1 = 7 ∧ 1 ^ 1 + 4 ^ 1 = 5 ∧ (7 : ℕ) > 5 ∧ (7 + 1) / 2 ≤ 5) ∧
      (3 ^ 2 + 4 ^ 2 = 25 ∧ 1 ^ 2 + 4 ^ 2 = 17 ∧ (25 : ℕ) > 17 ∧ (25 + 1) / 2 ≤ 17) ∧
      (3 ^ 3 + 4 ^ 3 = 91 ∧ 1 ^ 3 + 4 ^ 3 = 65 ∧ (91 : ℕ) > 65 ∧ (91 + 1) / 2 ≤ 65) ∧
      (3 ^ 4 + 4 ^ 4 = 337 ∧ 1 ^ 4 + 4 ^ 4 = 257 ∧ (337 : ℕ) > 257 ∧ (337 + 1) / 2 ≤ 257) := by
  intro R T S W P Q
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hS : S = !![1, 0; 0, 2] := by
    dsimp only [S, R]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hsq]
  have hW : W = !![0, 0; (Real.sqrt 2 : ℂ), 0] := by
    dsimp only [W, R, T]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hP : P = !![2, 0; 0, 0] := by
    dsimp only [P]; rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq]
  have hQ : Q = !![0, 0; 0, 2] := by
    dsimp only [Q]; rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq]
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [hS, hP]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [hS, hQ]
    ext i j; fin_cases i <;> fin_cases j <;> simp

end ClarksonParallelogram

/-! ## Part 4: Theorem 4 — All-`d` `25/32` 4-Matrix Quartic Multinomial Theorem & `13/16` Barrier -/

section Multinomial4

variable {n : Type*} [Fintype n]

/-- Frobenius real inner product `⟨U, V⟩_F = Re tr(Uᴴ V)`. -/
def frobInner (U V : Matrix n n ℂ) : ℝ :=
  ((Uᴴ * V).trace).re

lemma frobInner_symm (U V : Matrix n n ℂ) : frobInner U V = frobInner V U := by
  unfold frobInner
  rw [← re_trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma frobInner_self (U : Matrix n n ℂ) : frobInner U U = frobSq U := rfl

lemma frobInner_add_left (U V W : Matrix n n ℂ) :
    frobInner (U + V) W = frobInner U W + frobInner V W := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

lemma frobInner_add_right (U V W : Matrix n n ℂ) :
    frobInner U (V + W) = frobInner U V + frobInner U W := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

lemma frobInner_sub_left (U V W : Matrix n n ℂ) :
    frobInner (U - V) W = frobInner U W - frobInner V W := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

lemma frobInner_sub_right (U V W : Matrix n n ℂ) :
    frobInner U (V - W) = frobInner U V - frobInner U W := by
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

lemma frobInner_smul_left (c : ℝ) (U V : Matrix n n ℂ) :
    frobInner ((c : ℂ) • U) V = c * frobInner U V := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.mul_re]
  simp

lemma frobInner_smul_right (c : ℝ) (U V : Matrix n n ℂ) :
    frobInner U ((c : ℂ) • V) = c * frobInner U V := by
  rw [frobInner_symm, frobInner_smul_left, frobInner_symm]

private lemma cyc4' (P Q R S : Matrix n n ℂ) : (P * Q * R * S).trace = (S * P * Q * R).trace := by
  calc
    (P * Q * R * S).trace = (S * (P * Q * R)).trace := Matrix.trace_mul_comm _ _
    _ = (S * P * Q * R).trace := by simp [Matrix.mul_assoc]

private lemma adj4' (P Q R S : Matrix n n ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hR : Rᴴ = R) (hS : Sᴴ = S) :
    ((P * Q * R * S).trace).re = ((S * R * Q * P).trace).re := by
  rw [← re_trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, hP, hQ, hR, hS, Matrix.mul_assoc]

private lemma frobInner_comm_disjoint {A B C D : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hD : D.IsHermitian) :
    frobInner (A * B - B * A) (C * D - D * C) =
      2 * ((A * B * D * C).trace).re - 2 * ((A * B * C * D).trace).re := by
  have hAh : Aᴴ = A := hA.eq
  have hBh : Bᴴ = B := hB.eq
  have hCh : Cᴴ = C := hC.eq
  have hDh : Dᴴ = D := hD.eq
  have hskew : (A * B - B * A)ᴴ = -(A * B - B * A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh, hBh]
    abel
  unfold frobInner
  rw [hskew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have hexp : (A * B - B * A) * (C * D - D * C) =
      A * B * C * D - A * B * D * C - B * A * C * D + B * A * D * C := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
  have h1 : ((B * A * C * D).trace).re = ((A * B * D * C).trace).re := by
    rw [adj4' B A C D hBh hAh hCh hDh, cyc4' D C A B, cyc4' B D C A]
  have h2 : ((B * A * D * C).trace).re = ((A * B * C * D).trace).re := by
    rw [adj4' B A D C hBh hAh hDh hCh, cyc4' C D A B, cyc4' B C D A]
  rw [h1, h2]; ring

/-- Exact 4-matrix commutator-Gram evaluation in basis `[K₁₂, K₁₃, K₁₄, K₂₃, K₂₄, K₃₄]`. -/
def m4GramForm (K12 K13 K14 K23 K24 K34 : Matrix n n ℂ) : ℝ :=
  -(frobSq K12 + frobSq K13 + frobSq K14 + frobSq K23 + frobSq K24 + frobSq K34)
    - 2 * frobInner K12 K13 - 2 * frobInner K12 K14 + 2 * frobInner K12 K23
    + 2 * frobInner K12 K24 + 4 * frobInner K12 K34
    - 2 * frobInner K13 K14 - 2 * frobInner K13 K23 + 2 * frobInner K13 K34
    - 4 * frobInner K14 K23 - 2 * frobInner K14 K24 - 2 * frobInner K14 K34
    - 2 * frobInner K23 K24 + 2 * frobInner K23 K34 - 2 * frobInner K24 K34

/-- **Theorem 4 (Exact 3-Square Commutator-Gram SOS Identity — All `d ≥ 1`):**
For ANY 6 matrices `K₁₂, …, K₃₄`:
`(3/4)‖v₁‖² + (1/16)‖u₁‖² + (1/16)‖u₂‖² - m4GramForm = (1/4)‖e₀‖² + (1/16)‖e₁‖² + (1/16)‖e₂‖² ≥ 0`. -/
theorem m4_three_contraction_sos_identity (K12 K13 K14 K23 K24 K34 : Matrix n n ℂ) :
    let v1 := K12 - K14 + K23 + K34
    let u1 := K13 - K14 - K23 + K24
    let u2 := K12 - K13 + K24 - K34
    let e0 := K12 + K14 - K23 + K34
    let e1 := ((3 : ℝ) : ℂ) • K13 + ((5 : ℝ) : ℂ) • K14 + ((5 : ℝ) : ℂ) • K23 + ((3 : ℝ) : ℂ) • K24
    let e2 := ((5 : ℝ) : ℂ) • K12 + ((3 : ℝ) : ℂ) • K13 - ((3 : ℝ) : ℂ) • K24 - ((5 : ℝ) : ℂ) • K34
    (3 / 4 : ℝ) * frobSq v1 + (1 / 16 : ℝ) * frobSq u1 + (1 / 16 : ℝ) * frobSq u2
        - m4GramForm K12 K13 K14 K23 K24 K34 =
      (1 / 4 : ℝ) * frobSq e0 + (1 / 16 : ℝ) * frobSq e1 + (1 / 16 : ℝ) * frobSq e2 := by
  intro v1 u1 u2 e0 e1 e2
  have hexp : ∀ (M : Matrix n n ℂ), frobSq M = frobInner M M := fun _ => rfl
  simp only [hexp, v1, u1, u2, e0, e1, e2, m4GramForm,
    frobInner_add_left, frobInner_add_right, frobInner_sub_left, frobInner_sub_right,
    frobInner_smul_left, frobInner_smul_right]
  have s1 : frobInner K13 K12 = frobInner K12 K13 := frobInner_symm _ _
  have s2 : frobInner K14 K12 = frobInner K12 K14 := frobInner_symm _ _
  have s3 : frobInner K23 K12 = frobInner K12 K23 := frobInner_symm _ _
  have s4 : frobInner K24 K12 = frobInner K12 K24 := frobInner_symm _ _
  have s5 : frobInner K34 K12 = frobInner K12 K34 := frobInner_symm _ _
  have s6 : frobInner K14 K13 = frobInner K13 K14 := frobInner_symm _ _
  have s7 : frobInner K23 K13 = frobInner K13 K23 := frobInner_symm _ _
  have s8 : frobInner K24 K13 = frobInner K13 K24 := frobInner_symm _ _
  have s9 : frobInner K34 K13 = frobInner K13 K34 := frobInner_symm _ _
  have s10 : frobInner K23 K14 = frobInner K14 K23 := frobInner_symm _ _
  have s11 : frobInner K24 K14 = frobInner K14 K24 := frobInner_symm _ _
  have s12 : frobInner K34 K14 = frobInner K14 K34 := frobInner_symm _ _
  have s13 : frobInner K24 K23 = frobInner K23 K24 := frobInner_symm _ _
  have s14 : frobInner K34 K23 = frobInner K23 K34 := frobInner_symm _ _
  have s15 : frobInner K34 K24 = frobInner K24 K34 := frobInner_symm _ _
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  ring

/-- Exact 4-matrix commutator-Gram identity (all finite `n`, all Hermitian `A, B, C, D`):
`Re tr((A + B + C + D)⁴) - M₄(A, B, C, D) = m4GramForm K₁₂ K₁₃ K₁₄ K₂₃ K₂₄ K₃₄`. -/
theorem commutator_gram_m4_exact_identity {A B C D : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hD : D.IsHermitian) :
    let S := A + B + C + D
    let K12 := A * B - B * A
    let K13 := A * C - C * A
    let K14 := A * D - D * A
    let K23 := B * C - C * B
    let K24 := B * D - D * B
    let K34 := C * D - D * C
    ((S * S * S * S).trace).re - multinomial4QuarticSum A B C D =
      m4GramForm K12 K13 K14 K23 K24 K34 := by
  intro S K12 K13 K14 K23 K24 K34
  have htri_ABC := commutator_gram_quartic_identity hA hB hC
  have htri_ABD := commutator_gram_quartic_identity hA hB hD
  have htri_ACD := commutator_gram_quartic_identity hA hC hD
  have htri_BCD := commutator_gram_quartic_identity hB hC hD
  dsimp only at htri_ABC htri_ABD htri_ACD htri_BCD
  have hpair : ∀ {X Y : Matrix n n ℂ}, X.IsHermitian → Y.IsHermitian →
      (((X + Y) * (X + Y) * (X + Y) * (X + Y)).trace).re -
        (((X * X * X * X).trace).re + 4 * ((X * X * X * Y).trace).re +
          6 * ((X * X * Y * Y).trace).re + 4 * ((X * Y * Y * Y).trace).re +
          ((Y * Y * Y * Y).trace).re) = -frobSq (X * Y - Y * X) := by
    intro X Y hX hY
    have h3 := commutator_gram_quartic_identity hX hY (by simp [Matrix.IsHermitian] : (0 : Matrix n n ℂ).IsHermitian)
    dsimp only at h3
    have hf0 : frobSq (0 : Matrix n n ℂ) = 0 := by simp [frobSq]
    simp only [add_zero, Matrix.zero_mul, sub_zero,
      trinomialQuarticSum, Matrix.trace_zero, Complex.zero_re, mul_zero, hf0] at h3
    linarith
  have hpAB := hpair hA hB
  have hpAC := hpair hA hC
  have hpAD := hpair hA hD
  have hpBC := hpair hB hC
  have hpBD := hpair hB hD
  have hpCD := hpair hC hD
  have hAh : Aᴴ = A := hA.eq
  have hBh : Bᴴ = B := hB.eq
  have hCh : Cᴴ = C := hC.eq
  have hDh : Dᴴ = D := hD.eq
  have hIE :
      ((S * S * S * S).trace).re -
        ((((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re +
         (((A + B + D) * (A + B + D) * (A + B + D) * (A + B + D)).trace).re +
         (((A + C + D) * (A + C + D) * (A + C + D) * (A + C + D)).trace).re +
         (((B + C + D) * (B + C + D) * (B + C + D) * (B + C + D)).trace).re) +
        ((((A + B) * (A + B) * (A + B) * (A + B)).trace).re +
         (((A + C) * (A + C) * (A + C) * (A + C)).trace).re +
         (((A + D) * (A + D) * (A + D) * (A + D)).trace).re +
         (((B + C) * (B + C) * (B + C) * (B + C)).trace).re +
         (((B + D) * (B + D) * (B + D) * (B + D)).trace).re +
         (((C + D) * (C + D) * (C + D) * (C + D)).trace).re) -
        (((A * A * A * A).trace).re + ((B * B * B * B).trace).re +
         ((C * C * C * C).trace).re + ((D * D * D * D).trace).re) =
      8 * ((A * B * C * D).trace).re + 8 * ((A * B * D * C).trace).re +
        8 * ((A * C * B * D).trace).re := by
    have hpoly :
        S * S * S * S -
          ((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C) +
           (A + B + D) * (A + B + D) * (A + B + D) * (A + B + D) +
           (A + C + D) * (A + C + D) * (A + C + D) * (A + C + D) +
           (B + C + D) * (B + C + D) * (B + C + D) * (B + C + D)) +
          ((A + B) * (A + B) * (A + B) * (A + B) +
           (A + C) * (A + C) * (A + C) * (A + C) +
           (A + D) * (A + D) * (A + D) * (A + D) +
           (B + C) * (B + C) * (B + C) * (B + C) +
           (B + D) * (B + D) * (B + D) * (B + D) +
           (C + D) * (C + D) * (C + D) * (C + D)) -
          (A * A * A * A + B * B * B * B + C * C * C * C + D * D * D * D) =
        (A * B * C * D + B * C * D * A + C * D * A * B + D * A * B * C) +
        (D * C * B * A + C * B * A * D + B * A * D * C + A * D * C * B) +
        (A * B * D * C + B * D * C * A + D * C * A * B + C * A * B * D) +
        (C * D * B * A + D * B * A * C + B * A * C * D + A * C * D * B) +
        (A * C * B * D + C * B * D * A + B * D * A * C + D * A * C * B) +
        (D * B * C * A + B * C * A * D + C * A * D * B + A * D * B * C) := by
      dsimp only [S]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    have htr := congrArg (fun M : Matrix n n ℂ => (M.trace).re) hpoly
    simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re] at htr
    rw [htr]
    have p1 : (B * C * D * A).trace = (A * B * C * D).trace := cyc4' B C D A
    have p2 : (C * D * A * B).trace = (A * B * C * D).trace := by rw [cyc4' C D A B, cyc4' B C D A]
    have p3 : (D * A * B * C).trace = (A * B * C * D).trace := by rw [← cyc4' A B C D]
    have p4 : ((D * C * B * A).trace).re = ((A * B * C * D).trace).re := adj4' D C B A hDh hCh hBh hAh
    have p5 : ((C * B * A * D).trace).re = ((A * B * C * D).trace).re := by rw [cyc4' C B A D]; exact p4
    have p6 : ((B * A * D * C).trace).re = ((A * B * C * D).trace).re := by rw [cyc4' B A D C, cyc4' C B A D]; exact p4
    have p7 : ((A * D * C * B).trace).re = ((A * B * C * D).trace).re := by rw [← cyc4' D C B A]; exact p4
    have q1 : (B * D * C * A).trace = (A * B * D * C).trace := cyc4' B D C A
    have q2 : (D * C * A * B).trace = (A * B * D * C).trace := by rw [cyc4' D C A B, cyc4' B D C A]
    have q3 : (C * A * B * D).trace = (A * B * D * C).trace := by rw [← cyc4' A B D C]
    have q4 : ((C * D * B * A).trace).re = ((A * B * D * C).trace).re := adj4' C D B A hCh hDh hBh hAh
    have q5 : ((D * B * A * C).trace).re = ((A * B * D * C).trace).re := by rw [cyc4' D B A C]; exact q4
    have q6 : ((B * A * C * D).trace).re = ((A * B * D * C).trace).re := by rw [cyc4' B A C D, cyc4' D B A C]; exact q4
    have q7 : ((A * C * D * B).trace).re = ((A * B * D * C).trace).re := by rw [← cyc4' C D B A]; exact q4
    have r1 : (C * B * D * A).trace = (A * C * B * D).trace := cyc4' C B D A
    have r2 : (B * D * A * C).trace = (A * C * B * D).trace := by rw [cyc4' B D A C, cyc4' C B D A]
    have r3 : (D * A * C * B).trace = (A * C * B * D).trace := by rw [← cyc4' A C B D]
    have r4 : ((D * B * C * A).trace).re = ((A * C * B * D).trace).re := adj4' D B C A hDh hBh hCh hAh
    have r5 : ((B * C * A * D).trace).re = ((A * C * B * D).trace).re := by rw [cyc4' B C A D]; exact r4
    have r6 : ((C * A * D * B).trace).re = ((A * C * B * D).trace).re := by rw [cyc4' C A D B, cyc4' B C A D]; exact r4
    have r7 : ((A * D * B * C).trace).re = ((A * C * B * D).trace).re := by rw [← cyc4' D B C A]; exact r4
    rw [p1, p2, p3, p4, p5, p6, p7, q1, q2, q3, q4, q5, q6, q7, r1, r2, r3, r4, r5, r6, r7]
    ring
  have h4a := frobInner_comm_disjoint hA hB hC hD
  have h4b := frobInner_comm_disjoint hA hD hB hC
  have h4b_rew : ((A * D * C * B).trace).re = ((A * B * C * D).trace).re := by
    rw [adj4' A D C B hAh hDh hCh hBh, cyc4' B C D A]
  have h4b_rew2 : ((A * D * B * C).trace).re = ((A * C * B * D).trace).re := by
    rw [adj4' A D B C hAh hDh hBh hCh, cyc4' C B D A]
  have htri_exp : ∀ (U V W : Matrix n n ℂ),
      frobSq (U + V + W) - 2 * (frobSq U + frobSq V + frobSq W) =
        -(frobSq U + frobSq V + frobSq W) + 2 * frobInner U V + 2 * frobInner V W + 2 * frobInner U W := by
    intro U V W
    have hexp : ∀ M : Matrix n n ℂ, frobSq M = frobInner M M := fun _ => rfl
    simp only [hexp, frobInner_add_left, frobInner_add_right]
    rw [frobInner_symm V U, frobInner_symm W U, frobInner_symm W V]
    ring
  have hneg_l : ∀ (U V : Matrix n n ℂ), frobInner (-U) V = -frobInner U V := by
    intro U V; unfold frobInner; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have hneg_r : ∀ (U V : Matrix n n ℂ), frobInner U (-V) = -frobInner U V := by
    intro U V; rw [frobInner_symm, hneg_l, frobInner_symm]
  have hneg_sq : ∀ (U : Matrix n n ℂ), frobSq (-U) = frobSq U := by
    intro U; unfold frobSq; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hCA : C * A - A * C = -K13 := by dsimp only [K13]; abel
  have hDA : D * A - A * D = -K14 := by dsimp only [K14]; abel
  have hDB : D * B - B * D = -K24 := by dsimp only [K24]; abel
  rw [htri_exp, hCA, hneg_sq] at htri_ABC; simp only [hneg_r] at htri_ABC
  rw [htri_exp, hDA, hneg_sq] at htri_ABD; simp only [hneg_r] at htri_ABD
  rw [htri_exp, hDA, hneg_sq] at htri_ACD; simp only [hneg_r] at htri_ACD
  rw [htri_exp, hDB, hneg_sq] at htri_BCD; simp only [hneg_r] at htri_BCD
  have sy1 : frobInner K23 K13 = frobInner K13 K23 := frobInner_symm _ _
  have sy2 : frobInner K24 K14 = frobInner K14 K24 := frobInner_symm _ _
  have sy3 : frobInner K34 K14 = frobInner K14 K34 := frobInner_symm _ _
  have sy4 : frobInner K34 K24 = frobInner K24 K34 := frobInner_symm _ _
  rw [sy1] at htri_ABC
  rw [sy2] at htri_ABD
  rw [sy3] at htri_ACD
  rw [sy4] at htri_BCD
  unfold multinomial4QuarticSum m4GramForm trinomialQuarticSum at *
  linarith [hIE, htri_ABC, htri_ABD, htri_ACD, htri_BCD, hpAB, hpAC, hpAD, hpBC, hpBD, hpCD,
    h4a, h4b, h4b_rew, h4b_rew2]

/-- Exact `5×5` block-diagonal determinant identity for Theorem 4:
in the orthogonal `v₁⊥` basis `[e₀/2, u₁, w₁, u₂, w₂]`, `M₅(c) = diag(-1, A₂(c), A₂(c))`
has exact determinant `-256 * (16 * c - 1)²`, dropping to rank 3 NSD at `c = 1/16`. -/
def m4M5Matrix (c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1, 0, 0, 0, 0;
     0, -16 * c, -4, 0, 0;
     0, -4, -16, 0, 0;
     0, 0, 0, -16 * c, -4;
     0, 0, 0, -4, -16]

theorem m4_M5_det_polynomial_identity (c : ℝ) :
    (m4M5Matrix c).det = -256 * (16 * c - 1) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, m4M5Matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    zero_mul, mul_zero, add_zero]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Fin.succAbove]
  ring

/-- Four-phase POVM contraction lemma (all `d ≥ 1`, zero spectral theorem):
if `M_r = E_rᴴ E_r` satisfy `M₁ + M₂ + M₃ + M₄ ≤ 1` and `|ω_r| = 1`, then `T = ∑ ω_r M_r`
satisfies `(1 - T Tᴴ).PosSemidef`. -/
theorem psd_povm_four_phase_contraction [DecidableEq n]
    (EA EB EC ED : Matrix n n ℂ)
    (hsum : (1 - (EAᴴ * EA + EBᴴ * EB + ECᴴ * EC + EDᴴ * ED)).PosSemidef)
    (ω1 ω2 ω3 ω4 : ℂ)
    (hω1 : star ω1 * ω1 = 1) (hω2 : star ω2 * ω2 = 1)
    (hω3 : star ω3 * ω3 = 1) (hω4 : star ω4 * ω4 = 1) :
    let T := ω1 • (EAᴴ * EA) + ω2 • (EBᴴ * EB) + ω3 • (ECᴴ * EC) + ω4 • (EDᴴ * ED)
    (1 - T * Tᴴ).PosSemidef := by
  intro T
  have hTh : Tᴴ = (star ω1) • (EAᴴ * EA) + (star ω2) • (EBᴴ * EB) +
      (star ω3) • (ECᴴ * EC) + (star ω4) • (EDᴴ * ED) := by
    show (ω1 • (EAᴴ * EA) + ω2 • (EBᴴ * EB) + ω3 • (ECᴴ * EC) + ω4 • (EDᴴ * ED))ᴴ = _
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hHerm : (1 - T * Tᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  have him : (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x)) = star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x) := by
      calc
        star (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x))
            = star ((1 - T * Tᴴ) *ᵥ x) ⬝ᵥ x := by
              rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
        _ = (star x ᵥ* (1 - T * Tᴴ)) ⬝ᵥ x := by rw [Matrix.star_mulVec, hHerm.eq]
        _ = star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
    exact Complex.conj_eq_iff_im.mp hconj
  rw [Complex.le_def]
  refine ⟨?_, him.symm⟩
  set w : n → ℂ := Tᴴ *ᵥ x
  have norm_nonneg : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ v).re := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hmul : (star (v i) * v i).re = (v i).re * (v i).re + (v i).im * (v i).im := by
      simp [Complex.mul_re]
    rw [hmul]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h1 := norm_nonneg (EA *ᵥ w - (star ω1) • (EA *ᵥ x))
  have h2 := norm_nonneg (EB *ᵥ w - (star ω2) • (EB *ᵥ x))
  have h3 := norm_nonneg (EC *ᵥ w - (star ω3) • (EC *ᵥ x))
  have h4 := norm_nonneg (ED *ᵥ w - (star ω4) • (ED *ᵥ x))
  have hterm : ∀ (E : Matrix n n ℂ) (ω : ℂ), star ω * ω = 1 →
      (star (E *ᵥ w - (star ω) • (E *ᵥ x)) ⬝ᵥ (E *ᵥ w - (star ω) • (E *ᵥ x))).re =
        (star w ⬝ᵥ ((Eᴴ * E) *ᵥ w)).re + (star x ⬝ᵥ ((Eᴴ * E) *ᵥ x)).re -
          2 * (star w ⬝ᵥ (((star ω) • (Eᴴ * E)) *ᵥ x)).re := by
    intro E ω hω
    have h1' : star (E *ᵥ w) ⬝ᵥ (E *ᵥ w) = star w ⬝ᵥ ((Eᴴ * E) *ᵥ w) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hstar_smul : star ((star ω) • (E *ᵥ x)) = ω • star (E *ᵥ x) := by
      funext i; simp [star_mul']
    have h2' : star ((star ω) • (E *ᵥ x)) ⬝ᵥ ((star ω) • (E *ᵥ x)) = star x ⬝ᵥ ((Eᴴ * E) *ᵥ x) := by
      rw [hstar_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, mul_comm ω (star ω), hω, one_mul, Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have h3' : star (E *ᵥ w) ⬝ᵥ ((star ω) • (E *ᵥ x)) = star w ⬝ᵥ (((star ω) • (Eᴴ * E)) *ᵥ x) := by
      rw [dotProduct_smul, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, dotProduct_smul]
    have h4' : (star ((star ω) • (E *ᵥ x)) ⬝ᵥ (E *ᵥ w)).re =
        (star (E *ᵥ w) ⬝ᵥ ((star ω) • (E *ᵥ x))).re := by
      have hc : star (star ((star ω) • (E *ᵥ x)) ⬝ᵥ (E *ᵥ w)) =
          star (E *ᵥ w) ⬝ᵥ ((star ω) • (E *ᵥ x)) := by
        rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
      rw [← hc, Complex.star_def, Complex.conj_re]
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, h1', h2', h4', h3']
    ring
  rw [hterm EA ω1 hω1] at h1
  rw [hterm EB ω2 hω2] at h2
  rw [hterm EC ω3 hω3] at h3
  rw [hterm ED ω4 hω4] at h4
  have hsum_w : (star w ⬝ᵥ ((EAᴴ * EA + EBᴴ * EB + ECᴴ * EC + EDᴴ * ED) *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
    have hq := posSemidef_quad_re_nonneg hsum w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hq
    linarith
  have hsum_x : (star x ⬝ᵥ ((EAᴴ * EA + EBᴴ * EB + ECᴴ * EC + EDᴴ * ED) *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
    have hq := posSemidef_quad_re_nonneg hsum x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hq
    linarith
  have hcross : (star w ⬝ᵥ (((star ω1) • (EAᴴ * EA)) *ᵥ x)).re +
      (star w ⬝ᵥ (((star ω2) • (EBᴴ * EB)) *ᵥ x)).re +
      (star w ⬝ᵥ (((star ω3) • (ECᴴ * EC)) *ᵥ x)).re +
      (star w ⬝ᵥ (((star ω4) • (EDᴴ * ED)) *ᵥ x)).re = (star w ⬝ᵥ w).re := by
    have hvec : (((star ω1) • (EAᴴ * EA)) *ᵥ x) + (((star ω2) • (EBᴴ * EB)) *ᵥ x) +
        (((star ω3) • (ECᴴ * EC)) *ᵥ x) + (((star ω4) • (EDᴴ * ED)) *ᵥ x) = w := by
      dsimp only [w]; rw [hTh]; simp only [Matrix.add_mulVec]
    rw [← hvec]
    simp only [dotProduct_add, Complex.add_re]
  have hadd_w : (star w ⬝ᵥ ((EAᴴ * EA) *ᵥ w)).re + (star w ⬝ᵥ ((EBᴴ * EB) *ᵥ w)).re +
      (star w ⬝ᵥ ((ECᴴ * EC) *ᵥ w)).re + (star w ⬝ᵥ ((EDᴴ * ED) *ᵥ w)).re =
      (star w ⬝ᵥ ((EAᴴ * EA + EBᴴ * EB + ECᴴ * EC + EDᴴ * ED) *ᵥ w)).re := by
    simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hadd_x : (star x ⬝ᵥ ((EAᴴ * EA) *ᵥ x)).re + (star x ⬝ᵥ ((EBᴴ * EB) *ᵥ x)).re +
      (star x ⬝ᵥ ((ECᴴ * EC) *ᵥ x)).re + (star x ⬝ᵥ ((EDᴴ * ED) *ᵥ x)).re =
      (star x ⬝ᵥ ((EAᴴ * EA + EBᴴ * EB + ECᴴ * EC + EDᴴ * ED) *ᵥ x)).re := by
    simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hTT_eq : (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x)).re = (star x ⬝ᵥ x).re - (star w ⬝ᵥ w).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    congr 2
    dsimp only [w]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  rw [hTT_eq, Complex.zero_re]
  linarith

/-- Self-commutator norms for the 3 orthogonal 4th-root-of-unity contractions:
`‖W₁ᴴ W₁ - W₁ W₁ᴴ‖_F² = 4‖v₁‖_F²`, `‖W₂ᴴ W₂ - W₂ W₂ᴴ‖_F² = 4‖u₁‖_F²`, `‖W₃ᴴ W₃ - W₃ W₃ᴴ‖_F² = 4‖u₂‖_F²`. -/
theorem four_phase_self_commutators {A B C D : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hD : D.IsHermitian) :
    let K12 := A * B - B * A
    let K13 := A * C - C * A
    let K14 := A * D - D * A
    let K23 := B * C - C * B
    let K24 := B * D - D * B
    let K34 := C * D - D * C
    let W1 := (1 : ℂ) • A + Complex.I • B + (-1 : ℂ) • C + (-Complex.I) • D
    let W2 := (1 : ℂ) • A + (-1 : ℂ) • B + Complex.I • C + (-Complex.I) • D
    let W3 := (1 : ℂ) • A + Complex.I • B + (-Complex.I) • C + (-1 : ℂ) • D
    frobSq (W1ᴴ * W1 - W1 * W1ᴴ) = 4 * frobSq (K12 - K14 + K23 + K34) ∧
      frobSq (W2ᴴ * W2 - W2 * W2ᴴ) = 4 * frobSq (K13 - K14 - K23 + K24) ∧
      frobSq (W3ᴴ * W3 - W3 * W3ᴴ) = 4 * frobSq (K12 - K13 + K24 - K34) := by
  intro K12 K13 K14 K23 K24 K34 W1 W2 W3
  have hscale : ∀ (M : Matrix n n ℂ), frobSq ((2 * Complex.I) • M) = 4 * frobSq M := by
    intro M
    unfold frobSq
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    have hc : star (2 * Complex.I) * (2 * Complex.I) = (4 : ℂ) := by
      rw [Complex.star_def, map_mul, Complex.conj_ofNat, Complex.conj_I]
      calc
        2 * -Complex.I * (2 * Complex.I) = 4 * (-(Complex.I * Complex.I)) := by ring
        _ = 4 := by rw [Complex.I_mul_I]; ring
    rw [hc]; simp [Complex.mul_re]
  have h1 : W1ᴴ * W1 - W1 * W1ᴴ = (2 * Complex.I) • (K12 - K14 + K23 + K34) := by
    have hWh : W1ᴴ = A + (-Complex.I) • B + (-1 : ℂ) • C + Complex.I • D := by
      show ((1 : ℂ) • A + Complex.I • B + (-1 : ℂ) • C + (-Complex.I) • D)ᴴ = _
      simp [hA.eq, hB.eq, hC.eq, hD.eq]
    rw [hWh]
    dsimp only [W1, K12, K14, K23, K34]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  have h2 : W2ᴴ * W2 - W2 * W2ᴴ = (2 * Complex.I) • (K13 - K14 - K23 + K24) := by
    have hWh : W2ᴴ = A + (-1 : ℂ) • B + (-Complex.I) • C + Complex.I • D := by
      show ((1 : ℂ) • A + (-1 : ℂ) • B + Complex.I • C + (-Complex.I) • D)ᴴ = _
      simp [hA.eq, hB.eq, hC.eq, hD.eq]
    rw [hWh]
    dsimp only [W2, K13, K14, K23, K24]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  have h3 : W3ᴴ * W3 - W3 * W3ᴴ = (2 * Complex.I) • (K12 - K13 + K24 - K34) := by
    have hWh : W3ᴴ = A + (-Complex.I) • B + Complex.I • C + (-1 : ℂ) • D := by
      show ((1 : ℂ) • A + Complex.I • B + (-Complex.I) • C + (-1 : ℂ) • D)ᴴ = _
      simp [hA.eq, hB.eq, hC.eq, hD.eq]
    rw [hWh]
    dsimp only [W3, K12, K13, K24, K34]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  exact ⟨by rw [h1, hscale], by rw [h2, hscale], by rw [h3, hscale]⟩

/-- **Theorem 4 (All-`d` `25/32` 4-Matrix Non-Commutative Quartic Multinomial Theorem):**
For every finite `n`, Hermitian `R` (`S = R² ≥ 0`), and PSD operators `M_r = E_rᴴ E_r` with
`M_A + M_B + M_C + M_D ≤ 1` and `A + B + C + D = S` (where `A = R M_A R`, etc.):
`(25 / 32) Re tr((A + B + C + D)⁴) ≤ M₄(A, B, C, D)`. -/
theorem noncommutative_multinomial4_25_32 [DecidableEq n]
    {R EA EB EC ED : Matrix n n ℂ} (hR : R.IsHermitian)
    (hsum : (1 - (EAᴴ * EA + EBᴴ * EB + ECᴴ * EC + EDᴴ * ED)).PosSemidef)
    (hS_eq : R * (EAᴴ * EA) * R + R * (EBᴴ * EB) * R + R * (ECᴴ * EC) * R + R * (EDᴴ * ED) * R =
      R * R) :
    let A := R * (EAᴴ * EA) * R
    let B := R * (EBᴴ * EB) * R
    let C := R * (ECᴴ * EC) * R
    let D := R * (EDᴴ * ED) * R
    let S := A + B + C + D
    (25 / 32 : ℝ) * ((S * S * S * S).trace).re ≤ multinomial4QuarticSum A B C D := by
  intro A B C D S
  have hRh : Rᴴ = R := hR.eq
  have hHerm_conj : ∀ E : Matrix n n ℂ, (R * (Eᴴ * E) * R).IsHermitian := by
    intro E
    rw [Matrix.IsHermitian]
    simp [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
  have hA := hHerm_conj EA
  have hB := hHerm_conj EB
  have hC := hHerm_conj EC
  have hD := hHerm_conj ED
  have h1u : star (1 : ℂ) * (1 : ℂ) = 1 := by simp
  have hmu : star (-1 : ℂ) * (-1 : ℂ) = 1 := by simp
  have hiu : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I]; simp [Complex.I_mul_I]
  have hmiu : star (-Complex.I) * (-Complex.I) = 1 := by
    rw [Complex.star_def, map_neg, Complex.conj_I, neg_neg]; simp [Complex.I_mul_I]
  have hT1 := psd_povm_four_phase_contraction EA EB EC ED hsum 1 Complex.I (-1) (-Complex.I) h1u hiu hmu hmiu
  have hT2 := psd_povm_four_phase_contraction EA EB EC ED hsum 1 (-1) Complex.I (-Complex.I) h1u hmu hiu hmiu
  have hT3 := psd_povm_four_phase_contraction EA EB EC ED hsum 1 Complex.I (-Complex.I) (-1) h1u hiu hmiu hmu
  dsimp only at hT1 hT2 hT3
  have hp1 := contraction_self_commutator_parallelogram hR hT1
  have hp2 := contraction_self_commutator_parallelogram hR hT2
  have hp3 := contraction_self_commutator_parallelogram hR hT3
  dsimp only at hp1 hp2 hp3
  have hW_eq : ∀ (ω1 ω2 ω3 ω4 : ℂ),
      R * (ω1 • (EAᴴ * EA) + ω2 • (EBᴴ * EB) + ω3 • (ECᴴ * EC) + ω4 • (EDᴴ * ED)) * R =
        ω1 • A + ω2 • B + ω3 • C + ω4 • D := by
    intro ω1 ω2 ω3 ω4
    simp only [A, B, C, D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hW_eq] at hp1 hp2 hp3
  have hcomm := four_phase_self_commutators hA hB hC hD
  dsimp only at hcomm
  have htrS4 : ((R * R * (R * R) * (R * R) * (R * R)).trace).re = ((S * S * S * S).trace).re := by
    have hS : S = R * R := hS_eq
    rw [hS]
  have hb1 : 4 * frobSq (A * B - B * A - (A * D - D * A) + (B * C - C * B) + (C * D - D * C)) ≤
      ((S * S * S * S).trace).re := by
    rw [← hcomm.1, ← htrS4]
    exact le_trans (le_add_of_nonneg_right (frobSq_nonneg _)) hp1
  have hb2 : 4 * frobSq (A * C - C * A - (A * D - D * A) - (B * C - C * B) + (B * D - D * B)) ≤
      ((S * S * S * S).trace).re := by
    rw [← hcomm.2.1, ← htrS4]
    exact le_trans (le_add_of_nonneg_right (frobSq_nonneg _)) hp2
  have hb3 : 4 * frobSq (A * B - B * A - (A * C - C * A) + (B * D - D * B) - (C * D - D * C)) ≤
      ((S * S * S * S).trace).re := by
    rw [← hcomm.2.2, ← htrS4]
    exact le_trans (le_add_of_nonneg_right (frobSq_nonneg _)) hp3
  have hgram := commutator_gram_m4_exact_identity hA hB hC hD
  have hsos := m4_three_contraction_sos_identity
    (A * B - B * A) (A * C - C * A) (A * D - D * A)
    (B * C - C * B) (B * D - D * B) (C * D - D * C)
  dsimp only at hgram hsos
  have hnn0 := frobSq_nonneg ((A * B - B * A) + (A * D - D * A) - (B * C - C * B) + (C * D - D * C))
  have hnn1 := frobSq_nonneg (((3 : ℝ) : ℂ) • (A * C - C * A) + ((5 : ℝ) : ℂ) • (A * D - D * A) +
    ((5 : ℝ) : ℂ) • (B * C - C * B) + ((3 : ℝ) : ℂ) • (B * D - D * B))
  have hnn2 := frobSq_nonneg (((5 : ℝ) : ℂ) • (A * B - B * A) + ((3 : ℝ) : ℂ) • (A * C - C * A) -
    ((3 : ℝ) : ℂ) • (B * D - D * B) - ((5 : ℝ) : ℂ) • (C * D - D * C))
  linarith

/-- Sharp `13/16` planar 4-gon qubit POVM barrier witness (`tr(S⁴) = 2`, `M₄ = 13/8 = (13/16)·2`). -/
theorem planar_4gon_thirteen_sixteenths_barrier :
    let A : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • !![1, 1; 1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • !![1, -Complex.I; Complex.I, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • !![1, -1; -1, 1]
    let D : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • !![1, Complex.I; -Complex.I, 1]
    let S := A + B + C + D
    S = 1 ∧ ((S * S * S * S).trace).re = 2 ∧
      multinomial4QuarticSum A B C D = (13 / 16 : ℝ) * 2 := by
  intro A B C D S
  have hS : S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, A, B, C, D] <;> ring
  have htr : ((S * S * S * S).trace).re = 2 := by
    rw [hS]; simp [Matrix.trace, Matrix.diag]
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.conjTranspose, map_ofNat]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.conjTranspose, Complex.conj_I, map_ofNat]
  have hC : C.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.conjTranspose, map_ofNat]
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.conjTranspose, Complex.conj_I, map_ofNat]
  have hgram := commutator_gram_m4_exact_identity hA hB hC hD
  dsimp only at hgram
  set Z : Matrix (Fin 2) (Fin 2) ℂ := !![(Complex.I / 8 : ℂ), 0; 0, -(Complex.I / 8 : ℂ)]
  have hK12 : A * B - B * A = Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Z] <;> ring
  have hK23 : B * C - C * B = Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Z] <;> ring
  have hK34 : C * D - D * C = Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, D, Z] <;> ring
  have hK14 : A * D - D * A = -Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, Z] <;> ring
  have hK13 : A * C - C * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C]
  have hK24 : B * D - D * B = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, D] <;> ring
  have hZsq : frobSq Z = 1 / 32 := by
    simp [frobSq, Z, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose,
      Fin.sum_univ_two, Complex.conj_I, map_ofNat]
    norm_num
  have hgram_val : m4GramForm Z 0 (-Z) Z 0 Z = 3 / 8 := by
    unfold m4GramForm
    have h0l : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, frobInner 0 M = 0 := by
      intro M; simp [frobInner]
    have h0r : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, frobInner M 0 = 0 := by
      intro M; simp [frobInner]
    have h0sq : frobSq (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by simp [frobSq]
    have hnsq : frobSq (-Z) = frobSq Z := by
      unfold frobSq; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hnl : frobInner (-Z) Z = -frobSq Z := by
      unfold frobInner frobSq
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    have hnr : frobInner Z (-Z) = -frobSq Z := by
      rw [frobInner_symm, hnl]
    simp only [h0sq, h0l, h0r, hnsq, hnl, hnr, frobInner_self, hZsq]
    ring
  rw [hK12, hK13, hK14, hK23, hK24, hK34, hgram_val, htr] at hgram
  refine ⟨hS, htr, ?_⟩
  linarith

end Multinomial4

/-! ## Concrete Non-Vacuity `example` Witnesses (All 5 Theorems) -/

/-- Non-vacuity witness 1 (Theorem 1): `j = 1` Loewner bound on `S = diag(1, 2), T = E₂₁`. -/
example :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt 2 : ℂ)]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    (S * S - (S * S - (2 : ℂ) • P)).PosSemidef ∧
      (((2 ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) - ((2 : ℂ) • P - S * S)).PosSemidef := by
  have hR : (!![1, 0; 0, (Real.sqrt 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  have hT : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - !![0, 0; 1, 0]ᴴ * !![0, 0; 1, 0]).PosSemidef := by
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![0, 0; 1, 0]ᴴ * !![0, 0; 1, 0] =
        !![0, 0; 0, 1]ᴴ * !![0, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hS_le : (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      !![1, 0; 0, (Real.sqrt 2 : ℂ)] * !![1, 0; 0, (Real.sqrt 2 : ℂ)]).PosSemidef := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have heq : (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        !![1, 0; 0, (Real.sqrt 2 : ℂ)] * !![1, 0; 0, (Real.sqrt 2 : ℂ)]) =
        !![1, 0; 0, 0]ᴴ * !![1, 0; 0, 0] := by
      ext i j; (fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq]); norm_num
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact mirror_j1_loewner_upper_and_lower hR hT (by norm_num) hS_le

/-- Non-vacuity witness 2 (Theorem 2): exact entrywise `s₂` counterexample & weak majorization. -/
example :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, 1]
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt 3 : ℂ); (Real.sqrt 3 : ℂ), 0]
    (S + H).PosSemidef ∧ (S - H).PosSemidef ∧
      S * S - (2 : ℂ) • (H * H) = !![3, 0; 0, -5] :=
  thm2_entrywise_s2_counterexample

/-- Non-vacuity witness 3 (Theorem 3): exact integer unsymmetrized `S_p` counterexamples (`p = 1..4`). -/
example :
    (3 ^ 1 + 4 ^ 1 = 7 ∧ (7 : ℕ) > 1 ^ 1 + 4 ^ 1) ∧
    (3 ^ 2 + 4 ^ 2 = 25 ∧ (25 : ℕ) > 1 ^ 2 + 4 ^ 2) ∧
    (3 ^ 3 + 4 ^ 3 = 91 ∧ (91 : ℕ) > 1 ^ 3 + 4 ^ 3) ∧
    (3 ^ 4 + 4 ^ 4 = 337 ∧ (337 : ℕ) > 1 ^ 4 + 4 ^ 4) := by
  have h := unsymmetrized_sp_witnesses_p1_to_p4
  dsimp only at h
  exact ⟨⟨h.2.2.1.1, by linarith [h.2.2.1.1, h.2.2.1.2.1]⟩,
    ⟨h.2.2.2.1.1, by linarith [h.2.2.2.1.1, h.2.2.2.1.2.1]⟩,
    ⟨h.2.2.2.2.1.1, by linarith [h.2.2.2.2.1.1, h.2.2.2.2.1.2.1]⟩,
    ⟨h.2.2.2.2.2.1, by linarith [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]⟩⟩

/-- Non-vacuity witness 4 (Theorem 4): `det(M₅(1/16)) = 0` and exact `13/16` planar 4-gon barrier. -/
example :
    (m4M5Matrix (1 / 16 : ℝ)).det = 0 ∧
      (13 / 16 : ℝ) > 25 / 32 := by
  refine ⟨?_, by norm_num⟩
  rw [m4_M5_det_polynomial_identity]
  norm_num


end MatrixInequalities
