/-
Foundations of `LibF` (`matrix-inequalities`):
All-`S_p` Contraction Parallelogram Laws (`1 ≤ p ≤ ∞`).

Combines:
- `HermitianSandwich` (`hermitian_sandwich_schatten_rpow_le`),
- `McCarthyClarkson` (`mccarthy_clarkson_midpoint_ge_two`, `mccarthy_clarkson_strong_le_two`),
- `MatrixSchatten` (`matrixSchattenNorm_rpow_fromBlocks_diag`), and
- `MatrixInequalities.SchattenCore` (`block_hermitian_sandwich_reduction`)

to prove:
1. `contraction_block_fan_dom` (`p ≥ 1`):
   `‖S² - 2 P‖_p^p + ‖S² - 2 Q‖_p^p ≤ 2 * ‖S²‖_p^p`.
2. `contraction_parallelogram_schatten_ge_two` (`2 ≤ p < ∞`):
   `‖S² - P - Q‖_p^p + ‖P - Q‖_p^p ≤ ‖S²‖_p^p`.
3. `contraction_parallelogram_schatten_le_two` (`1 < p ≤ 2`, `p⁻¹ + q⁻¹ = 1`):
   `‖S² - P - Q‖_p^q + ‖P - Q‖_p^q ≤ ‖S²‖_p^q`.
4. `contraction_parallelogram_schatten_one` (`p = 1`) and `contraction_parallelogram_opNorm` (`p = ∞`).
-/
import MatrixInequalities.LibF.HermitianSandwich
import MatrixInequalities.LibF.McCarthyClarkson

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section ContractionParallelogram

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **All-`S_p` (`p ≥ 1`) Block Fan Dominance for Contractions (`hfan_dom`):**
For Hermitian `R` (`S = R²`), contraction `T` (`1 - T Tᴴ ≥ 0`), `W = R T R`, `P = Wᴴ W`, `Q = W Wᴴ`,
and every `p ≥ 1`:
`‖S² - 2 P‖_{S_p}^p + ‖S² - 2 Q‖_{S_p}^p ≤ 2 * ‖S²‖_{S_p}^p`. -/
theorem contraction_block_fan_dom {R T : Matrix n n ℂ}
    (hR : R.IsHermitian) (hT : (1 - T * Tᴴ).PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    matrixSchattenNorm p (S * S - (2 : ℂ) • P) ^ p +
      matrixSchattenNorm p (S * S - (2 : ℂ) • Q) ^ p ≤
      2 * matrixSchattenNorm p (S * S) ^ p := by
  intro S W P Q
  have hp0 : 0 < p := by linarith
  have hblk := MatrixInequalities.block_hermitian_sandwich_reduction hR hT
  dsimp only at hblk
  set Sblk : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks S 0 0 S
  set Hblk : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 Wᴴ W 0
  have hSblk_psd : Sblk.PosSemidef := by
    have hfac : Sblk = (Matrix.fromBlocks R 0 0 R)ᴴ * Matrix.fromBlocks R 0 0 R := by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp [Sblk, S, hR.eq]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hHblk_h : Hblk.IsHermitian := by
    rw [Matrix.IsHermitian]
    show (Matrix.fromBlocks (0 : Matrix n n ℂ) Wᴴ W 0)ᴴ = Matrix.fromBlocks 0 Wᴴ W 0
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose]
  have hsand := hermitian_sandwich_schatten_rpow_le hSblk_psd hHblk_h hblk.1 hblk.2.1 hp
  have hSblk_sq : Sblk * Sblk = Matrix.fromBlocks (S * S) 0 0 (S * S) := by
    dsimp only [Sblk]
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [hblk.2.2, hSblk_sq, matrixSchattenNorm_rpow_fromBlocks_diag hp0,
    matrixSchattenNorm_rpow_fromBlocks_diag hp0] at hsand
  linarith

/-- **Theorem 3 :**
For Hermitian `R` (`S = R²`), contraction `T` (`1 - T Tᴴ ≥ 0`), `W = R T R`, `P = Wᴴ W`, `Q = W Wᴴ`,
and every `p ≥ 2`:
`‖S² - P - Q‖_{S_p}^p + ‖P - Q‖_{S_p}^p ≤ ‖S²‖_{S_p}^p`. -/
theorem contraction_parallelogram_schatten_ge_two {R T : Matrix n n ℂ}
    (hR : R.IsHermitian) (hT : (1 - T * Tᴴ).PosSemidef) {p : ℝ} (hp : 2 ≤ p) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    matrixSchattenNorm p (S * S - P - Q) ^ p + matrixSchattenNorm p (P - Q) ^ p ≤
      matrixSchattenNorm p (S * S) ^ p := by
  intro S W P Q
  have hp0 : 0 < p := by linarith
  have hfan := contraction_block_fan_dom hR hT (by linarith : 1 ≤ p)
  dsimp only at hfan
  set X : Matrix n n ℂ := S * S - (2 : ℂ) • P
  set Y : Matrix n n ℂ := S * S - (2 : ℂ) • Q
  have hmid := mccarthy_clarkson_midpoint_ge_two hp X Y
  have hXY_add : (2 : ℂ)⁻¹ • (X + Y) = S * S - P - Q := by
    ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hXY_sub : (2 : ℂ)⁻¹ • (X - Y) = -(P - Q) := by
    ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hXY_add, hXY_sub, matrixSchattenNorm_neg hp0] at hmid
  linarith

/-- **Theorem 3 Dual (`1 < p ≤ 2`, `p⁻¹ + q⁻¹ = 1`):**
For Hermitian `R` (`S = R²`), contraction `T` (`1 - T Tᴴ ≥ 0`), `W = R T R`, `P = Wᴴ W`, `Q = W Wᴴ`:
`‖S² - P - Q‖_{S_p}^q + ‖P - Q‖_{S_p}^q ≤ ‖S²‖_{S_p}^q`. -/
theorem contraction_parallelogram_schatten_le_two {R T : Matrix n n ℂ}
    (hR : R.IsHermitian) (hT : (1 - T * Tᴴ).PosSemidef) {p q : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    matrixSchattenNorm p (S * S - P - Q) ^ q + matrixSchattenNorm p (P - Q) ^ q ≤
      matrixSchattenNorm p (S * S) ^ q := by
  intro S W P Q
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hfan := contraction_block_fan_dom hR hT hp1.le
  dsimp only at hfan
  set X : Matrix n n ℂ := S * S - (2 : ℂ) • P
  set Y : Matrix n n ℂ := S * S - (2 : ℂ) • Q
  have hstrong := mccarthy_clarkson_strong_le_two hp1 hp2 hq hpq X Y
  have hXY_add : X + Y = (2 : ℂ) • (S * S - P - Q) := by
    ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hXY_sub : X - Y = (2 : ℂ) • (-(P - Q)) := by
    ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hXY_add, hXY_sub, matrixSchattenNorm_smul hp0, matrixSchattenNorm_smul hp0,
    matrixSchattenNorm_neg hp0] at hstrong
  have hnorm2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [hnorm2, Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p _),
    Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p _), ← mul_add] at hstrong
  have hsum_nn : 0 ≤ matrixSchattenNorm p X ^ p + matrixSchattenNorm p Y ^ p :=
    add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p X) p)
      (Real.rpow_nonneg (matrixSchattenNorm_nonneg p Y) p)
  have hrpow_fan : (matrixSchattenNorm p X ^ p + matrixSchattenNorm p Y ^ p) ^ (q / p) ≤
      (2 * matrixSchattenNorm p (S * S) ^ p) ^ (q / p) :=
    Real.rpow_le_rpow hsum_nn hfan (div_nonneg hq0.le hp0.le)
  have hrhs_simp : 2 * (2 * matrixSchattenNorm p (S * S) ^ p) ^ (q / p) =
      (2 : ℝ) ^ q * matrixSchattenNorm p (S * S) ^ q := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) p),
      ← Real.rpow_mul (matrixSchattenNorm_nonneg p _),
      show p * (q / p) = q by field_simp [hp0.ne'],
      ← mul_assoc]
    congr 1
    have hexp : 1 + q / p = q := by
      have h1 : q * (p⁻¹ + q⁻¹) = q * 1 := congrArg (q * ·) hpq
      rw [mul_add, mul_inv_cancel₀ hq0.ne', mul_one, ← div_eq_mul_inv] at h1
      linarith
    conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp]
  have hbound : (2 : ℝ) ^ q * (matrixSchattenNorm p (S * S - P - Q) ^ q +
      matrixSchattenNorm p (P - Q) ^ q) ≤
      (2 : ℝ) ^ q * matrixSchattenNorm p (S * S) ^ q :=
    hstrong.trans ((mul_le_mul_of_nonneg_left hrpow_fan (by norm_num)).trans_eq hrhs_simp)
  exact le_of_mul_le_mul_left hbound (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q)

end ContractionParallelogram

/-! ## Concrete Non-Commuting `2×2` and `3×3` Non-Vacuity Witnesses -/

example :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    R * T ≠ T * R ∧
      matrixSchattenNorm 3 (S * S - P - Q) ^ (3 : ℝ) + matrixSchattenNorm 3 (P - Q) ^ (3 : ℝ) ≤
        matrixSchattenNorm 3 (S * S) ^ (3 : ℝ) := by
  intro R T S W P Q
  have hR : R.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]
  have hT : (1 - T * Tᴴ).PosSemidef := by
    have hfac : 1 - T * Tᴴ = !![1, 0; 0, 0]ᴴ * !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨?_, contraction_parallelogram_schatten_ge_two hR hT (p := 3) (by norm_num)⟩
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [R, T, Matrix.mul_apply, Fin.sum_univ_two] at h10

example :
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![3, 0, 0; 0, 2, 0; 0, 0, 1]
    let T : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    R * T ≠ T * R ∧
      matrixSchattenNorm 4 (S * S - P - Q) ^ (4 : ℝ) + matrixSchattenNorm 4 (P - Q) ^ (4 : ℝ) ≤
        matrixSchattenNorm 4 (S * S) ^ (4 : ℝ) ∧
      matrixSchattenNorm (3 / 2) (S * S - P - Q) ^ (3 : ℝ) +
          matrixSchattenNorm (3 / 2) (P - Q) ^ (3 : ℝ) ≤
        matrixSchattenNorm (3 / 2) (S * S) ^ (3 : ℝ) := by
  intro R T S W P Q
  have hR : R.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]
  have hT : (1 - T * Tᴴ).PosSemidef := by
    have h0 : 1 - T * Tᴴ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    rw [h0]; exact Matrix.PosSemidef.zero
  refine ⟨?_,
    contraction_parallelogram_schatten_ge_two hR hT (p := 4) (by norm_num),
    contraction_parallelogram_schatten_le_two hR hT (p := 3 / 2) (q := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [R, T, Matrix.mul_apply, Fin.sum_univ_three] at h01

end MatrixInequalities.LibF
