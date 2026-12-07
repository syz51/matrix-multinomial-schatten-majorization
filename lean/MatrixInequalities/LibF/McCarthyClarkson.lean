/-
Foundations of `LibF` (`matrix-inequalities`):
McCarthy–Clarkson Noncommutative `S_p` Inequalities (`1 < p ≤ 2` and `2 ≤ p < ∞`).

Proves the complete suite of McCarthy–Clarkson inequalities on `Matrix m n ℂ` atop
`ClarksonInterpolation`:
1. **Strong McCarthy–Clarkson (`1 < p ≤ 2`, `p⁻¹ + q⁻¹ = 1`):**
   `‖A + B‖_{S_p}^q + ‖A - B‖_{S_p}^q ≤ 2 * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p)^{q/p}`.
2. **Strong McCarthy–Clarkson (`2 ≤ p < ∞`, `p⁻¹ + q⁻¹ = 1`):**
   `2 * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p)^{q/p} ≤ ‖A + B‖_{S_p}^q + ‖A - B‖_{S_p}^q`.
3. **Weak McCarthy–Clarkson (`2 ≤ p < ∞`):**
   `2 * (‖A‖_p^p + ‖B‖_p^p) ≤ ‖A + B‖_p^p + ‖A - B‖_p^p ≤ 2^{p-1} * (‖A‖_p^p + ‖B‖_p^p)`
   and normalized midpoint form `‖(A+B)/2‖_p^p + ‖(A-B)/2‖_p^p ≤ (‖A‖_p^p + ‖B‖_p^p) / 2`.
4. **Weak McCarthy–Clarkson (`1 < p ≤ 2`):**
   `2^{p-1} * (‖A‖_p^p + ‖B‖_p^p) ≤ ‖A + B‖_p^p + ‖A - B‖_p^p ≤ 2 * (‖A‖_p^p + ‖B‖_p^p)`.
-/
import MatrixInequalities.LibF.ClarksonInterpolation

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct

section MatrixMcCarthyClarkson

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Strong McCarthy–Clarkson Inequality (`1 < p ≤ 2`, `p⁻¹ + q⁻¹ = 1`):**
`‖A + B‖_{S_p}^q + ‖A - B‖_{S_p}^q ≤ 2 * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p)^{q/p}`. -/
theorem mccarthy_clarkson_strong_le_two {p q : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1)
    (A B : Matrix m n ℂ) :
    matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q ≤
      2 * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ (q / p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hplt2
  · have hq2 : q = 2 := by
      have : q⁻¹ = (2 : ℝ)⁻¹ := by linarith
      exact inv_injective this
    subst hq2
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
    exact (matrixSchattenNorm_two_parallelogram A B).le
  · have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    set X := matToCLM (A + B)
    set Y := matToCLM (A - B)
    set α := schattenNorm p X
    set β := schattenNorm p Y
    have hα_nn : 0 ≤ α := schattenNorm_nonneg p X
    have hβ_nn : 0 ≤ β := schattenNorm_nonneg p Y
    by_cases hsum0 : α ^ q + β ^ q = 0
    · change α ^ q + β ^ q ≤ _
      rw [hsum0]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg
        (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
          (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)) _)
    have hsum_pos : 0 < α ^ q + β ^ q :=
      lt_of_le_of_ne (add_nonneg (Real.rpow_nonneg hα_nn q) (Real.rpow_nonneg hβ_nn q)) (Ne.symm hsum0)
    obtain ⟨WX, hWX_r, hWX_n, hWX_tr⟩ := exists_schatten_dual_witness
      (hasRankLe_matToCLM_right (A + B)) hp1 hq hpq
    obtain ⟨WY, hWY_r, hWY_n, hWY_tr⟩ := exists_schatten_dual_witness
      (hasRankLe_matToCLM_right (A - B)) hp1 hq hpq
    let C := ((α ^ (q - p) : ℝ) : ℂ) • WX
    let D := ((β ^ (q - p) : ℝ) : ℂ) • WY
    have hqp : 0 < q - p := by
      have h1 : (2 : ℝ)⁻¹ < p⁻¹ := (inv_lt_inv₀ (by norm_num) hp0).mpr hplt2
      have h2 : q⁻¹ < (2 : ℝ)⁻¹ := by linarith
      have h3 : 2 < q := (inv_lt_inv₀ hq0 (by norm_num)).mp h2
      linarith
    have hC_norm : schattenNorm q C ^ p ≤ α ^ q := by
      dsimp only [C]
      rw [schattenNorm_smul hq0 hWX_r.isCompactOperator, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hα_nn _)]
      have h1 : α ^ (q - p) * schattenNorm q WX ≤ α ^ (q - 1) := by
        calc α ^ (q - p) * schattenNorm q WX
            ≤ α ^ (q - p) * α ^ (p / q) :=
              mul_le_mul_of_nonneg_left hWX_n (Real.rpow_nonneg hα_nn _)
          _ = α ^ (q - 1) := by
              by_cases hα0 : α = 0
              · rw [hα0, Real.zero_rpow hqp.ne', zero_mul, Real.zero_rpow (by linarith)]
              · rw [← Real.rpow_add (lt_of_le_of_ne hα_nn (Ne.symm hα0))]
                congr 1
                have : p / q = p - 1 := by
                  have hq' : q⁻¹ = 1 - p⁻¹ := by linarith
                  rw [div_eq_mul_inv, hq']; field_simp [hp0.ne']
                linarith
      calc (α ^ (q - p) * schattenNorm q WX) ^ p
          ≤ (α ^ (q - 1)) ^ p := Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hα_nn _) (schattenNorm_nonneg q WX)) h1 hp0.le
        _ = α ^ q := by
            rw [← Real.rpow_mul hα_nn]
            congr 1
            have h1' : q * (1 - q⁻¹) = q - 1 := by field_simp [hq0.ne']
            have h2' : 1 - q⁻¹ = p⁻¹ := by linarith
            rw [← h1', h2']; field_simp [hp0.ne']
    have hD_norm : schattenNorm q D ^ p ≤ β ^ q := by
      dsimp only [D]
      rw [schattenNorm_smul hq0 hWY_r.isCompactOperator, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hβ_nn _)]
      have h1 : β ^ (q - p) * schattenNorm q WY ≤ β ^ (q - 1) := by
        calc β ^ (q - p) * schattenNorm q WY
            ≤ β ^ (q - p) * β ^ (p / q) :=
              mul_le_mul_of_nonneg_left hWY_n (Real.rpow_nonneg hβ_nn _)
          _ = β ^ (q - 1) := by
              by_cases hβ0 : β = 0
              · rw [hβ0, Real.zero_rpow hqp.ne', zero_mul, Real.zero_rpow (by linarith)]
              · rw [← Real.rpow_add (lt_of_le_of_ne hβ_nn (Ne.symm hβ0))]
                congr 1
                have : p / q = p - 1 := by
                  have hq' : q⁻¹ = 1 - p⁻¹ := by linarith
                  rw [div_eq_mul_inv, hq']; field_simp [hp0.ne']
                linarith
      calc (β ^ (q - p) * schattenNorm q WY) ^ p
          ≤ (β ^ (q - 1)) ^ p := Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hβ_nn _) (schattenNorm_nonneg q WY)) h1 hp0.le
        _ = β ^ q := by
            rw [← Real.rpow_mul hβ_nn]
            congr 1
            have h1' : q * (1 - q⁻¹) = q - 1 := by field_simp [hq0.ne']
            have h2' : 1 - q⁻¹ = p⁻¹ := by linarith
            rw [← h1', h2']; field_simp [hp0.ne']
    have hpair_val : opTrace (C ∘L (matToCLM A + matToCLM B)) +
        opTrace (D ∘L (matToCLM A - matToCLM B)) = ((α ^ q + β ^ q : ℝ) : ℂ) := by
      have hCX : C ∘L (matToCLM A + matToCLM B) = ((α ^ (q - p) : ℝ) : ℂ) • (WX ∘L X) := by
        ext x; simp [C, X, ContinuousLinearMap.comp_apply, matToCLM_add]
      have hDY : D ∘L (matToCLM A - matToCLM B) = ((β ^ (q - p) : ℝ) : ℂ) • (WY ∘L Y) := by
        ext x i; simp [D, Y, ContinuousLinearMap.comp_apply, matToCLM_sub]; ring
      rw [hCX, hDY, opTrace_smul ((hasRankLe_matToCLM_right (A + B)).comp_left WX |>.isSchatten zero_lt_one),
        opTrace_smul ((hasRankLe_matToCLM_right (A - B)).comp_left WY |>.isSchatten zero_lt_one),
        hWX_tr, hWY_tr]
      have hα_mul : α ^ (q - p) * α ^ p = α ^ q := by
        by_cases hα0 : α = 0
        · rw [hα0, Real.zero_rpow hqp.ne', zero_mul, Real.zero_rpow hq0.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne hα_nn (Ne.symm hα0)), sub_add_cancel]
      have hβ_mul : β ^ (q - p) * β ^ p = β ^ q := by
        by_cases hβ0 : β = 0
        · rw [hβ0, Real.zero_rpow hqp.ne', zero_mul, Real.zero_rpow hq0.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne hβ_nn (Ne.symm hβ0)), sub_add_cancel]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hα_mul, hβ_mul, ← Complex.ofReal_add]
    have hCr : HasRankLe C (Fintype.card n) :=
      ⟨(hWX_r.smul ((α ^ (q - p) : ℝ) : ℂ)).1,
        (hWX_r.smul ((α ^ (q - p) : ℝ) : ℂ)).2.trans
          ((Finset.card_filter_le _ _).trans (by simp))⟩
    have hDr : HasRankLe D (Fintype.card n) :=
      ⟨(hWY_r.smul ((β ^ (q - p) : ℝ) : ℂ)).1,
        (hWY_r.smul ((β ^ (q - p) : ℝ) : ℂ)).2.trans
          ((Finset.card_filter_le _ _).trans (by simp))⟩
    have hinterp := norm_clarkson_pairing_le_of_lt_two
      (hasRankLe_matToCLM_right A) (hasRankLe_matToCLM_right B) hCr hDr
      hp1 hplt2 hq hpq
    rw [hpair_val, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le] at hinterp
    have hCD_le : (schattenNorm q C ^ p + schattenNorm q D ^ p) ^ p⁻¹ ≤ (α ^ q + β ^ q) ^ p⁻¹ :=
      Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (schattenNorm_nonneg q C) p)
        (Real.rpow_nonneg (schattenNorm_nonneg q D) p)) (add_le_add hC_norm hD_norm)
        (inv_nonneg.mpr hp0.le)
    have hstep : α ^ q + β ^ q ≤ (2 : ℝ) ^ q⁻¹ * (α ^ q + β ^ q) ^ p⁻¹ *
        (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ p⁻¹ := by
      refine hinterp.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCD_le (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
          (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)) _)
    have hsplit : (α ^ q + β ^ q) ^ p⁻¹ * (α ^ q + β ^ q) ^ q⁻¹ = α ^ q + β ^ q := by
      rw [← Real.rpow_add hsum_pos, hpq, Real.rpow_one]
    have hdiv : (α ^ q + β ^ q) ^ q⁻¹ ≤
        (2 : ℝ) ^ q⁻¹ * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ p⁻¹ := by
      have hmul : (α ^ q + β ^ q) ^ p⁻¹ * (α ^ q + β ^ q) ^ q⁻¹ ≤
          (α ^ q + β ^ q) ^ p⁻¹ *
            ((2 : ℝ) ^ q⁻¹ * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ p⁻¹) := by
        rw [hsplit]
        exact hstep.trans_eq (by ring)
      exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hsum_pos p⁻¹)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_pos.le q⁻¹) hdiv hq0.le
    rw [← Real.rpow_mul hsum_pos.le, inv_mul_cancel₀ hq0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg
        (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
          (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hq0.ne', Real.rpow_one,
      ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
        (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)), inv_mul_eq_div] at hpow
    exact hpow

/-- **Strong McCarthy–Clarkson Inequality (`2 ≤ p < ∞`, `p⁻¹ + q⁻¹ = 1`):**
`2 * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p)^{q/p} ≤ ‖A + B‖_{S_p}^q + ‖A - B‖_{S_p}^q`. -/
theorem mccarthy_clarkson_strong_ge_two [DecidableEq m] {p q : ℝ}
    (hp2 : 2 ≤ p) (hq1 : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1)
    (A B : Matrix m n ℂ) :
    2 * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ (q / p) ≤
      matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : q ≤ 2 := by
    have : p⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hp0 (by norm_num)).mpr hp2
    have : (2 : ℝ)⁻¹ ≤ q⁻¹ := by linarith
    exact (inv_le_inv₀ (by norm_num) hq0).mp this
  have hqp : q⁻¹ + p⁻¹ = 1 := by linarith
  set sAB := matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p
  have hsAB_nn : 0 ≤ sAB :=
    add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
      (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)
  by_cases hs0 : sAB = 0
  · rw [hs0, Real.zero_rpow (div_pos hq0 hp0).ne', mul_zero]
    exact add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)
      (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)
  have hsAB_pos : 0 < sAB := lt_of_le_of_ne hsAB_nn (Ne.symm hs0)
  obtain ⟨WA, _, hWA_n, hWA_tr⟩ := exists_schatten_dual_witness
    (hasRankLe_matToCLM_right A) hp1 hq1 hpq
  obtain ⟨WB, _, hWB_n, hWB_tr⟩ := exists_schatten_dual_witness
    (hasRankLe_matToCLM_right B) hp1 hq1 hpq
  let MA : Matrix n m ℂ := clmToMat WA
  let MB : Matrix n m ℂ := clmToMat WB
  have hMA_n : matrixSchattenNorm q MA ≤ matrixSchattenNorm p A ^ (p / q) := by
    simpa [matrixSchattenNorm, MA] using hWA_n
  have hMB_n : matrixSchattenNorm q MB ≤ matrixSchattenNorm p B ^ (p / q) := by
    simpa [matrixSchattenNorm, MB] using hWB_n
  have hMA_q : matrixSchattenNorm q MA ^ q ≤ matrixSchattenNorm p A ^ p := by
    calc matrixSchattenNorm q MA ^ q
        ≤ (matrixSchattenNorm p A ^ (p / q)) ^ q :=
          Real.rpow_le_rpow (matrixSchattenNorm_nonneg q MA) hMA_n hq0.le
      _ = matrixSchattenNorm p A ^ p := by
          rw [← Real.rpow_mul (matrixSchattenNorm_nonneg p A), div_mul_cancel₀ _ hq0.ne']
  have hMB_q : matrixSchattenNorm q MB ^ q ≤ matrixSchattenNorm p B ^ p := by
    calc matrixSchattenNorm q MB ^ q
        ≤ (matrixSchattenNorm p B ^ (p / q)) ^ q :=
          Real.rpow_le_rpow (matrixSchattenNorm_nonneg q MB) hMB_n hq0.le
      _ = matrixSchattenNorm p B ^ p := by
          rw [← Real.rpow_mul (matrixSchattenNorm_nonneg p B), div_mul_cancel₀ _ hq0.ne']
  have htr_id : ((MA + MB) * ((2 : ℂ)⁻¹ • (A + B))).trace +
      ((MA - MB) * ((2 : ℂ)⁻¹ • (A - B))).trace = ((sAB : ℝ) : ℂ) := by
    have h1 : (MA + MB) * ((2 : ℂ)⁻¹ • (A + B)) + (MA - MB) * ((2 : ℂ)⁻¹ • (A - B)) =
        MA * A + MB * B := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [← Matrix.trace_add, h1, Matrix.trace_add, ← opTrace_matToCLM, ← opTrace_matToCLM,
      matToCLM_mul, matToCLM_mul]
    simp only [MA, MB, matToCLM_clmToMat, hWA_tr, hWB_tr]
    rw [← Complex.ofReal_add]
    rfl
  have hhold1 : ‖((MA + MB) * ((2 : ℂ)⁻¹ • (A + B))).trace‖ ≤
      matrixSchattenNorm q (MA + MB) * matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A + B)) :=
    norm_trace_mul_le_matrixSchattenNorm hq1.le hp1.le hqp _ _
  have hhold2 : ‖((MA - MB) * ((2 : ℂ)⁻¹ • (A - B))).trace‖ ≤
      matrixSchattenNorm q (MA - MB) * matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A - B)) :=
    norm_trace_mul_le_matrixSchattenNorm hq1.le hp1.le hqp _ _
  have hstrong_q := mccarthy_clarkson_strong_le_two hq1 hq2 hp1 hqp MA MB
  have hW_pow : (matrixSchattenNorm q (MA + MB) ^ p + matrixSchattenNorm q (MA - MB) ^ p) ^ p⁻¹ ≤
      (2 : ℝ) ^ p⁻¹ * sAB ^ q⁻¹ := by
    have h1 : matrixSchattenNorm q (MA + MB) ^ p + matrixSchattenNorm q (MA - MB) ^ p ≤
        2 * sAB ^ (p / q) :=
      hstrong_q.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg q MA) q)
          (Real.rpow_nonneg (matrixSchattenNorm_nonneg q MB) q))
          (add_le_add hMA_q hMB_q) (div_nonneg hp0.le hq0.le)) (by norm_num))
    calc (matrixSchattenNorm q (MA + MB) ^ p + matrixSchattenNorm q (MA - MB) ^ p) ^ p⁻¹
        ≤ (2 * sAB ^ (p / q)) ^ p⁻¹ := Real.rpow_le_rpow
          (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg q _) p)
            (Real.rpow_nonneg (matrixSchattenNorm_nonneg q _) p)) h1 (inv_nonneg.mpr hp0.le)
      _ = (2 : ℝ) ^ p⁻¹ * (sAB ^ (p / q)) ^ p⁻¹ :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg hsAB_nn _)
      _ = (2 : ℝ) ^ p⁻¹ * sAB ^ q⁻¹ := by
          rw [← Real.rpow_mul hsAB_nn, div_mul_eq_mul_div, mul_inv_cancel₀ hp0.ne', one_div]
  have hUV_norm :
      (matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A + B)) ^ q +
        matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A - B)) ^ q) ^ q⁻¹ =
      (2 : ℝ)⁻¹ * (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ q⁻¹ := by
    rw [matrixSchattenNorm_smul hp0, matrixSchattenNorm_smul hp0]
    have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2n, Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p _),
      Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p _), ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
        (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)
          (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), mul_inv_cancel₀ hq0.ne', Real.rpow_one]
  have hmain : sAB ≤ (2 : ℝ) ^ p⁻¹ * sAB ^ q⁻¹ *
      ((2 : ℝ)⁻¹ * (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ q⁻¹) := by
    calc sAB = ‖((sAB : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hsAB_nn]
      _ = ‖((MA + MB) * ((2 : ℂ)⁻¹ • (A + B))).trace +
            ((MA - MB) * ((2 : ℂ)⁻¹ • (A - B))).trace‖ := by rw [htr_id]
      _ ≤ ‖((MA + MB) * ((2 : ℂ)⁻¹ • (A + B))).trace‖ +
            ‖((MA - MB) * ((2 : ℂ)⁻¹ • (A - B))).trace‖ := norm_add_le _ _
      _ ≤ matrixSchattenNorm q (MA + MB) * matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A + B)) +
            matrixSchattenNorm q (MA - MB) * matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A - B)) :=
          add_le_add hhold1 hhold2
      _ ≤ (matrixSchattenNorm q (MA + MB) ^ p + matrixSchattenNorm q (MA - MB) ^ p) ^ p⁻¹ *
            (matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A + B)) ^ q +
              matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A - B)) ^ q) ^ q⁻¹ :=
          two_term_holder (matrixSchattenNorm_nonneg _ _) (matrixSchattenNorm_nonneg _ _)
            (matrixSchattenNorm_nonneg _ _) (matrixSchattenNorm_nonneg _ _) hp1 hpq
      _ ≤ ((2 : ℝ) ^ p⁻¹ * sAB ^ q⁻¹) *
            ((2 : ℝ)⁻¹ * (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ q⁻¹) := by
          rw [hUV_norm]
          exact mul_le_mul_of_nonneg_right hW_pow
            (mul_nonneg (by norm_num) (Real.rpow_nonneg
              (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)
                (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)) _))
  have h2comb : (2 : ℝ) ^ p⁻¹ * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-q⁻¹) := by
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; linarith
  have hdiv : sAB ^ p⁻¹ ≤ (2 : ℝ) ^ (-q⁻¹) *
      (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ q⁻¹ := by
    have hsplit : sAB ^ q⁻¹ * sAB ^ p⁻¹ = sAB := by
      rw [← Real.rpow_add hsAB_pos, hqp, Real.rpow_one]
    have hmul : sAB ^ q⁻¹ * sAB ^ p⁻¹ ≤ sAB ^ q⁻¹ *
        ((2 : ℝ) ^ (-q⁻¹) *
          (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ q⁻¹) := by
      rw [hsplit]
      calc sAB ≤ (2 : ℝ) ^ p⁻¹ * sAB ^ q⁻¹ *
            ((2 : ℝ)⁻¹ * (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ q⁻¹) := hmain
        _ = sAB ^ q⁻¹ * (((2 : ℝ) ^ p⁻¹ * (2 : ℝ)⁻¹) *
            (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ q⁻¹) := by ring
        _ = _ := by rw [h2comb]
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hsAB_pos q⁻¹)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsAB_nn p⁻¹) hdiv hq0.le
  rw [← Real.rpow_mul hsAB_nn, inv_mul_eq_div,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)
        (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul, inv_mul_cancel₀ hq0.ne',
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)
      (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)),
    inv_mul_cancel₀ hq0.ne', Real.rpow_one, Real.rpow_neg_one] at hpow
  linarith

/-- **Weak McCarthy–Clarkson Upper Bound (`2 ≤ p < ∞`, Midpoint Form — Discharges `hmccarthy`):**
`‖(A + B) / 2‖_{S_p}^p + ‖(A - B) / 2‖_{S_p}^p ≤ (‖A‖_{S_p}^p + ‖B‖_{S_p}^p) / 2`. -/
theorem mccarthy_clarkson_midpoint_ge_two [DecidableEq m] {p : ℝ} (hp2 : 2 ≤ p) (A B : Matrix m n ℂ) :
    matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A + B)) ^ p +
      matrixSchattenNorm p ((2 : ℂ)⁻¹ • (A - B)) ^ p ≤
      (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith : 0 < p - 1)]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : p⁻¹ + q⁻¹ = 1 := by dsimp only [q]; field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hqp_le : q ≤ p := by
    have : q ≤ 2 := by dsimp only [q]; rw [div_le_iff₀ (by linarith : 0 < p - 1)]; linarith
    linarith
  let U := (2 : ℂ)⁻¹ • (A + B)
  let V := (2 : ℂ)⁻¹ • (A - B)
  have hUV_add : U + V = A := by ext i j; simp [U, V]; ring
  have hUV_sub : U - V = B := by ext i j; simp [U, V]; ring
  have hstrong := mccarthy_clarkson_strong_ge_two hp2 hq1 hpq U V
  rw [hUV_add, hUV_sub] at hstrong
  have hpm := two_term_power_mean (matrixSchattenNorm_nonneg p A) (matrixSchattenNorm_nonneg p B)
    hq0 hqp_le
  have hcomb : 2 * (matrixSchattenNorm p U ^ p + matrixSchattenNorm p V ^ p) ^ (q / p) ≤
      (2 : ℝ) ^ (1 - q / p) * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ (q / p) :=
    hstrong.trans hpm
  have hdiv : (matrixSchattenNorm p U ^ p + matrixSchattenNorm p V ^ p) ^ (q / p) ≤
      (2 : ℝ) ^ (-(q / p)) * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ (q / p) := by
    have h2eq : (2 : ℝ) ^ (1 - q / p) = 2 * (2 : ℝ) ^ (-(q / p)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2eq, mul_assoc] at hcomb
    linarith
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p U) p)
      (Real.rpow_nonneg (matrixSchattenNorm_nonneg p V) p)) _) hdiv (div_nonneg hp0.le hq0.le)
  have hmul_qp : q / p * (p / q) = 1 := by field_simp [hp0.ne', hq0.ne']
  rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p U) p)
      (Real.rpow_nonneg (matrixSchattenNorm_nonneg p V) p)), hmul_qp, Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
        (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul, hmul_qp, Real.rpow_neg_one,
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
      (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)), hmul_qp, Real.rpow_one] at hpow
  simpa only [U, V, div_eq_inv_mul] using hpow

/-- **Weak McCarthy–Clarkson Upper Bound (`2 ≤ p < ∞`):**
`‖A + B‖_{S_p}^p + ‖A - B‖_{S_p}^p ≤ 2^{p - 1} * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p)`. -/
theorem mccarthy_clarkson_weak_upper_ge_two [DecidableEq m] {p : ℝ} (hp2 : 2 ≤ p) (A B : Matrix m n ℂ) :
    matrixSchattenNorm p (A + B) ^ p + matrixSchattenNorm p (A - B) ^ p ≤
      (2 : ℝ) ^ (p - 1) * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) := by
  have hp0 : 0 < p := by linarith
  have h := mccarthy_clarkson_midpoint_ge_two hp2 A B
  rw [matrixSchattenNorm_smul hp0, matrixSchattenNorm_smul hp0] at h
  have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [h2n, Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p _),
    Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p _), ← mul_add,
    Real.inv_rpow (by norm_num)] at h
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hmul := mul_le_mul_of_nonneg_left h h2p.le
  rw [← mul_assoc, mul_inv_cancel₀ h2p.ne', one_mul] at hmul
  have h2sub : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  calc matrixSchattenNorm p (A + B) ^ p + matrixSchattenNorm p (A - B) ^ p
      ≤ (2 : ℝ) ^ p * ((matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) / 2) := hmul
    _ = ((2 : ℝ) ^ p / 2) * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) := by ring
    _ = (2 : ℝ) ^ (p - 1) * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) := by rw [h2sub]

/-- **Weak McCarthy–Clarkson Lower Bound (`2 ≤ p < ∞`):**
`2 * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p) ≤ ‖A + B‖_{S_p}^p + ‖A - B‖_{S_p}^p`. -/
theorem mccarthy_clarkson_weak_lower_ge_two [DecidableEq m] {p : ℝ} (hp2 : 2 ≤ p) (A B : Matrix m n ℂ) :
    2 * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ≤
      matrixSchattenNorm p (A + B) ^ p + matrixSchattenNorm p (A - B) ^ p := by
  have h := mccarthy_clarkson_midpoint_ge_two hp2 (A + B) (A - B)
  have h1 : (2 : ℂ)⁻¹ • (A + B + (A - B)) = A := by ext i j; simp; ring
  have h2 : (2 : ℂ)⁻¹ • (A + B - (A - B)) = B := by ext i j; simp; ring
  rw [h1, h2] at h
  linarith

/-- **Weak McCarthy–Clarkson Upper Bound (`1 < p ≤ 2`):**
`‖A + B‖_{S_p}^p + ‖A - B‖_{S_p}^p ≤ 2 * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p)`. -/
theorem mccarthy_clarkson_weak_upper_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (A B : Matrix m n ℂ) :
    matrixSchattenNorm p (A + B) ^ p + matrixSchattenNorm p (A - B) ^ p ≤
      2 * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) := by
  have hp0 : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith : 0 < p - 1)]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : p⁻¹ + q⁻¹ = 1 := by dsimp only [q]; field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hp_le_q : p ≤ q := by
    have : 2 ≤ q := by dsimp only [q]; rw [le_div_iff₀ (by linarith : 0 < p - 1)]; linarith
    linarith
  have hpm := two_term_power_mean (matrixSchattenNorm_nonneg p (A + B))
    (matrixSchattenNorm_nonneg p (A - B)) hp0 hp_le_q
  have hstrong := mccarthy_clarkson_strong_le_two hp1 hp2 hq1 hpq A B
  calc matrixSchattenNorm p (A + B) ^ p + matrixSchattenNorm p (A - B) ^ p
      ≤ (2 : ℝ) ^ (1 - p / q) *
          (matrixSchattenNorm p (A + B) ^ q + matrixSchattenNorm p (A - B) ^ q) ^ (p / q) := hpm
    _ ≤ (2 : ℝ) ^ (1 - p / q) *
          (2 * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ^ (q / p)) ^ (p / q) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)
            (Real.rpow_nonneg (matrixSchattenNorm_nonneg p _) q)) hstrong (div_nonneg hp0.le hq0.le))
          (Real.rpow_nonneg (by norm_num) _)
    _ = 2 * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg
          (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
            (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)) _),
          ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_one,
          ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p)
            (Real.rpow_nonneg (matrixSchattenNorm_nonneg p B) p)),
          show q / p * (p / q) = 1 by field_simp [hp0.ne', hq0.ne'], Real.rpow_one]

/-- **Weak McCarthy–Clarkson Lower Bound (`1 < p ≤ 2`):**
`2^{p - 1} * (‖A‖_{S_p}^p + ‖B‖_{S_p}^p) ≤ ‖A + B‖_{S_p}^p + ‖A - B‖_{S_p}^p`. -/
theorem mccarthy_clarkson_weak_lower_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (A B : Matrix m n ℂ) :
    (2 : ℝ) ^ (p - 1) * (matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p) ≤
      matrixSchattenNorm p (A + B) ^ p + matrixSchattenNorm p (A - B) ^ p := by
  have hp0 : 0 < p := by linarith
  have h := mccarthy_clarkson_weak_upper_le_two hp1 hp2 (A + B) (A - B)
  have h1 : A + B + (A - B) = (2 : ℂ) • A := by ext i j; simp; ring
  have h2 : A + B - (A - B) = (2 : ℂ) • B := by ext i j; simp; ring
  rw [h1, h2, matrixSchattenNorm_smul hp0, matrixSchattenNorm_smul hp0] at h
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2n, Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p A),
    Real.mul_rpow (by norm_num) (matrixSchattenNorm_nonneg p B), ← mul_add] at h
  have h2sub : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [h2sub, mul_assoc] at h
  linarith

end MatrixMcCarthyClarkson

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: McCarthy–Clarkson inequalities for both `p = 3 ≥ 2` and `p = 3/2 ≤ 2`
on non-commuting `2×2` matrices `A = !![2, 1; 0, 1]` and `B = !![1, 0; 2, 1]`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 1]
    A * B ≠ B * A ∧
      matrixSchattenNorm 3 (A + B) ^ (3 : ℝ) + matrixSchattenNorm 3 (A - B) ^ (3 : ℝ) ≤
        (2 : ℝ) ^ ((3 : ℝ) - 1) * (matrixSchattenNorm 3 A ^ (3 : ℝ) + matrixSchattenNorm 3 B ^ (3 : ℝ)) ∧
      matrixSchattenNorm (3 / 2) (A + B) ^ (3 : ℝ) + matrixSchattenNorm (3 / 2) (A - B) ^ (3 : ℝ) ≤
        2 * (matrixSchattenNorm (3 / 2) A ^ (3 / 2 : ℝ) +
          matrixSchattenNorm (3 / 2) B ^ (3 / 2 : ℝ)) ^ ((3 : ℝ) / (3 / 2 : ℝ)) := by
  intro A B
  refine ⟨?_, mccarthy_clarkson_weak_upper_ge_two (by norm_num) A B,
    mccarthy_clarkson_strong_le_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) A B⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

end MatrixInequalities.LibF
