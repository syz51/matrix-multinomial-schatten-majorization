import Mathlib.Tactic
import MatrixInequalities.Defs
import MatrixInequalities.LibF.KyFanDominance

/-!
# Proof-Free Theorem Specification — Pillar 2: Schatten `S_p` Contraction Parallelogram & Hermitian Sandwich Majorization
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open MatrixInequalities.LibF

universe u

namespace MatrixInequalities

section SchattenStatements

theorem contraction_self_commutator_parallelogram_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    frobSq (P - Q) + frobSq (S * S - P - Q) ≤ ((S * S * S * S).trace).re := by
  sorry

theorem contraction_parallelogram_sharp_witness :
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    frobSq (P - Q) = 2 ∧ frobSq (S * S - P - Q) = 0 ∧ ((S * S * S * S).trace).re = 2 := by
  sorry

theorem mirror_eigenvalues₀_le_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - Tᴴ * T).PosSemidef) :
    ∃ (hSub : (S * S - (2 : ℂ) • ((psdSqrt hS * T * psdSqrt hS)ᴴ * (psdSqrt hS * T * psdSqrt hS))).IsHermitian)
      (hMir : ((2 : ℂ) • ((psdSqrt hS * T * psdSqrt hS)ᴴ * (psdSqrt hS * T * psdSqrt hS)) - S * S).IsHermitian)
      (hS2 : (S * S).IsHermitian),
      ∀ j : Fin (Fintype.card n),
        hSub.eigenvalues₀ j ≤ hS2.eigenvalues₀ j ∧ hMir.eigenvalues₀ j ≤ hS2.eigenvalues₀ j := by
  sorry

theorem contraction_parallelogram_schatten_ge_two_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef)
    {p : ℝ} (hp : 2 ≤ p) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    matrixSchattenNorm p (S * S - P - Q) ^ p + matrixSchattenNorm p (P - Q) ^ p ≤
      matrixSchattenNorm p (S * S) ^ p := by
  sorry

theorem contraction_parallelogram_schatten_le_two_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef)
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    matrixSchattenNorm p (S * S - P - Q) ^ q + matrixSchattenNorm p (P - Q) ^ q ≤
      matrixSchattenNorm p (S * S) ^ q := by
  sorry

theorem contraction_parallelogram_schatten_one_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    max (matrixSchattenNorm 1 (S * S - P - Q)) (matrixSchattenNorm 1 (P - Q)) ≤
      matrixSchattenNorm 1 (S * S) := by
  sorry

theorem contraction_parallelogram_opNorm_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    max (matrixSingularValue (S * S - P - Q) 0) (matrixSingularValue (P - Q) 0) ≤
      matrixSingularValue (S * S) 0 := by
  sorry

theorem unsymmetrized_sp_witnesses_schatten :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt 2 : ℂ)]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let W := R * T * R
    let P := Wᴴ * W
    S.PosSemidef ∧ R.IsHermitian ∧ R * R = S ∧ (1 - T * Tᴴ).PosSemidef ∧
    ∀ p ∈ ({(1 : ℝ), 2, 3, 4} : Finset ℝ),
      matrixSchattenNorm p (S * S) ^ p < matrixSchattenNorm p (S * S - (2 : ℂ) • P) ^ p := by
  sorry

theorem hermitian_sandwich_pow1_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]
    let H : Matrix (Fin 2) (Fin 2) ℂ := -S
    S.PosSemidef ∧ H.IsHermitian ∧ (S + H).PosSemidef ∧ (S - H).PosSemidef ∧
      matrixSchattenNorm 1 (S - (2 : ℂ) • H) = 3 * matrixSchattenNorm 1 S ∧
      matrixSchattenNorm 1 S < matrixSchattenNorm 1 (S - (2 : ℂ) • H) := by
  sorry

theorem hermitian_sandwich_pow3_pow4_psd_counterexamples :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (1 / 4 : ℂ)]
    let H : Matrix (Fin 2) (Fin 2) ℂ := (1 / 17 : ℂ) • !![1, 2; 2, 4]
    S.PosSemidef ∧ H.PosSemidef ∧ (S - H).PosSemidef ∧
      matrixSchattenNorm 1 (S ^ 3) < matrixSchattenNorm 1 (S ^ 3 - (2 : ℂ) • H ^ 3) ∧
      matrixSchattenNorm 1 (S ^ 4) < matrixSchattenNorm 1 (S ^ 4 - (2 : ℂ) • H ^ 4) := by
  sorry

theorem hermitian_sandwich_d3_cayley_unitary_counterexample :
    let S : Matrix (Fin 3) (Fin 3) ℂ := !![4, 0, 0; 0, 2, 0; 0, 0, 1]
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![2, 0, 0; 0, (Real.sqrt 2 : ℂ), 0; 0, 0, 1]
    let U : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    let M := R * (S - (2 : ℂ) • (U * S * Uᴴ)) * R
    R * R = S ∧ Uᴴ * U = 1 ∧ M = Matrix.diagonal ![(8 : ℂ), -12, -3] ∧
      matrixSchattenNorm 1 M = 23 ∧ matrixSchattenNorm 1 (S * S) = 21 ∧
      matrixSchattenNorm 1 (S * S) < matrixSchattenNorm 1 M := by
  sorry

end SchattenStatements

namespace LibF

section HermitianSandwichStatements

theorem hermitian_sandwich_block_projection_bound {n : Type u} [Fintype n] [DecidableEq n]
    {S H Ep Em : Matrix n n ℂ} (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef)
    (hEph : Ep.IsHermitian) (hEpid : Ep * Ep = Ep)
    (hEmh : Em.IsHermitian) (hEmid : Em * Em = Em)
    (hEpEm : Ep * Em = 0) {rp rm : ℕ}
    (htr_p : (Ep.trace).re = (rp : ℝ)) (htr_m : (Em.trace).re = (rm : ℝ))
    (hr : rp + rm ≤ Fintype.card n) :
    ((Ep * (S * S - (2 : ℂ) • (H * H))).trace).re -
      ((Em * (S * S - (2 : ℂ) • (H * H))).trace).re ≤
      matrixKyFanNorm (S * S) (rp + rm) := by
  sorry

theorem hermitian_sandwich_kyFan_le {n : Type u} [Fintype n] [DecidableEq n] {S H : Matrix n n ℂ}
    (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    matrixKyFanNorm (S * S - (2 : ℂ) • (H * H)) k ≤ matrixKyFanNorm (S * S) k := by
  sorry

theorem hermitian_sandwich_schatten_rpow_le {n : Type u} [Fintype n] [DecidableEq n] {S H : Matrix n n ℂ}
    (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) :
    matrixSchattenNorm p (S * S - (2 : ℂ) • (H * H)) ^ p ≤
      matrixSchattenNorm p (S * S) ^ p := by
  sorry

end HermitianSandwichStatements

end LibF

end MatrixInequalities
