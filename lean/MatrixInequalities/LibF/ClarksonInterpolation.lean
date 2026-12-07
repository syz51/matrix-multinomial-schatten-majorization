/-
Foundations of `LibF` (`matrix-inequalities`):
Complex Interpolation & Trace-Duality Engine for McCarthy–Clarkson `S_p` Inequalities.

Provides the reusable analytic interpolation core consumed by `McCarthyClarkson`:
1. Exact Hilbert–Schmidt parallelogram law (`hsNorm_parallelogram_law`,
   `matrixSchattenNorm_two_parallelogram`).
2. Scalar 2-term Hölder (`two_term_holder`) and power-mean (`two_term_power_mean`) helpers.
3. Sharp finite-rank Schatten dual witness (`exists_schatten_dual_witness`):
   `∃ W, HasRankLe W M ∧ ‖W‖_q ≤ ‖T‖_p^{p/q} ∧ opTrace (W ∘L T) = ‖T‖_p^p`.
4. Scaled holomorphic Schmidt family (`holoScaledSchmidt`) and Boas / Riesz–Thorin
   Hadamard Three-Lines pairing bound (`norm_clarkson_pairing_le_of_lt_two`):
   for `1 < p < 2`, `p⁻¹ + q⁻¹ = 1`,
   `‖opTrace (C ∘L (A + B)) + opTrace (D ∘L (A - B))‖ ≤
     2^{1/q} * (‖C‖_q^p + ‖D‖_q^p)^{1/p} * (‖A‖_p^p + ‖B‖_p^p)^{1/p}`.
-/
import MatrixInequalities.LibF.MatrixSchatten

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct

section ParallelogramAndHelpers

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Exact Hilbert–Schmidt parallelogram law for Hilbert–Schmidt operators. -/
theorem hsNorm_parallelogram_law {A B : H₁ →L[ℂ] H₂}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    hsNorm (A + B) ^ 2 + hsNorm (A - B) ^ 2 = 2 * (hsNorm A ^ 2 + hsNorm B ^ 2) := by
  have hplus : hsInner (A + B) (A + B) = hsInner A A + hsInner A B + hsInner B A + hsInner B B := by
    rw [hsInner_add_left hA hB (hA.add hB), hsInner_add_right hA hA hB, hsInner_add_right hB hA hB]; ring
  have hminus : hsInner (A - B) (A - B) = hsInner A A - hsInner A B - hsInner B A + hsInner B B := by
    have hsubA : A - B = A + (-1 : ℂ) • B := by ext x; simp [sub_eq_add_neg]
    rw [hsubA, hsInner_add_left hA (hB.smul (-1)) (hA.add (hB.smul (-1))),
      hsInner_add_right hA hA (hB.smul (-1)), hsInner_add_right (hB.smul (-1)) hA (hB.smul (-1)),
      hsInner_smul_right hA hB (-1), hsInner_smul_left hB hA (-1),
      hsInner_smul_left hB (hB.smul (-1)) (-1), hsInner_smul_right hB hB (-1)]
    simp; ring
  have hC : ((hsNorm (A + B) ^ 2 + hsNorm (A - B) ^ 2 : ℝ) : ℂ) =
      ((2 * (hsNorm A ^ 2 + hsNorm B ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat,
      ← hsInner_self_eq_hsNorm_sq (hA.add hB), ← hsInner_self_eq_hsNorm_sq (hA.sub hB),
      ← hsInner_self_eq_hsNorm_sq hA, ← hsInner_self_eq_hsNorm_sq hB, hplus, hminus]
    ring
  exact_mod_cast hC

/-- Exact Hilbert–Schmidt parallelogram law for complex matrices (`p = 2`). -/
theorem matrixSchattenNorm_two_parallelogram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) :
    matrixSchattenNorm 2 (A + B) ^ (2 : ℝ) + matrixSchattenNorm 2 (A - B) ^ (2 : ℝ) =
      2 * (matrixSchattenNorm 2 A ^ (2 : ℝ) + matrixSchattenNorm 2 B ^ (2 : ℝ)) := by
  have h := hsNorm_parallelogram_law
    (isSchatten_matToCLM A (by norm_num)) (isSchatten_matToCLM B (by norm_num))
  simpa only [matrixSchattenNorm, hsNorm, Real.rpow_two, matToCLM_add, matToCLM_sub] using h

/-- Scalar 2-term Hölder inequality: `x * y + u * v ≤ (x^p + u^p)^{1/p} * (y^q + v^q)^{1/q}`. -/
theorem two_term_holder {x y u v p q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) :
    x * y + u * v ≤ (x ^ p + u ^ p) ^ p⁻¹ * (y ^ q + v ^ q) ^ q⁻¹ := by
  have hpq' : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, hpq⟩
  have h := Real.inner_le_Lp_mul_Lq (s := (Finset.univ : Finset (Fin 2)))
    (f := ![x, u]) (g := ![y, v]) hpq'
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hu, abs_of_nonneg hv, one_div] at h
  exact (le_trans (by
    have h1 : x * y ≤ |x * y| := le_abs_self _
    have h2 : u * v ≤ |u * v| := le_abs_self _
    linarith) h)

/-- Scalar 2-term power-mean inequality for `0 < r ≤ s`:
`x^r + y^r ≤ 2^{1 - r/s} * (x^s + y^s)^{r/s}`. -/
theorem two_term_power_mean {x y r s : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) (hrs : r ≤ s) :
    x ^ r + y ^ r ≤ (2 : ℝ) ^ (1 - r / s) * (x ^ s + y ^ s) ^ (r / s) := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · rw [div_self hr.ne', sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
  · let a : ℝ := s / r
    let b : ℝ := s / (s - r)
    have ha : 1 < a := (one_lt_div hr).mpr hlt
    have hab : a⁻¹ + b⁻¹ = 1 := by
      dsimp only [a, b]
      field_simp [hs.ne', hr.ne', (by linarith : s - r ≠ 0)]
      ring
    have h := two_term_holder (Real.rpow_nonneg hx r) zero_le_one (Real.rpow_nonneg hy r)
      zero_le_one ha hab
    simp only [mul_one, Real.one_rpow] at h
    have hxa : (x ^ r) ^ a = x ^ s := by
      rw [← Real.rpow_mul hx]; congr 1; dsimp only [a]; field_simp [hr.ne']
    have hya : (y ^ r) ^ a = y ^ s := by
      rw [← Real.rpow_mul hy]; congr 1; dsimp only [a]; field_simp [hr.ne']
    have ha_inv : a⁻¹ = r / s := by dsimp only [a]; rw [inv_div]
    have hb_inv : b⁻¹ = 1 - r / s := by
      dsimp only [b]; rw [inv_div]; field_simp [hs.ne']
    rw [hxa, hya, ha_inv, hb_inv, show (1 : ℝ) + 1 = 2 by norm_num, mul_comm] at h
    exact h

/-- Sharp finite-rank dual witness in `S_q` for a finite-rank operator `T` (`1 < p, q`, `p⁻¹+q⁻¹=1`):
`∃ W, HasRankLe W M ∧ ‖W‖_q ≤ ‖T‖_p^{p/q} ∧ opTrace (W ∘L T) = ‖T‖_p^p`. -/
theorem exists_schatten_dual_witness {T : H₁ →L[ℂ] H₂} {M : ℕ} (hT : HasRankLe T M)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    ∃ W : H₂ →L[ℂ] H₁, HasRankLe W (activeIdx T M).card ∧
      schattenNorm q W ≤ schattenNorm p T ^ (p / q) ∧
      opTrace (W ∘L T) = ((schattenNorm p T ^ p : ℝ) : ℂ) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hT_K : IsCompactOperator T := hT.isCompactOperator
  let W : H₂ →L[ℂ] H₁ := (holoSchmidtOp T M (p - 1) 1)†
  have hW_rank : HasRankLe W (activeIdx T M).card := (hasRankLe_finset_sum_rankOne _ _ _ _).adjoint
  have hW_eq : W = ∑ k ∈ activeIdx T M,
      ((singularValue T k ^ (p - 1) : ℝ) : ℂ) •
        rankOne ℂ (schmidtRightVec T k) (schmidtLeftVec T k) := by
    dsimp only [W, holoSchmidtOp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpos : 0 < singularValue T k :=
      lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm (Finset.mem_filter.mp hk).2)
    rw [map_smulₛₗ, InnerProductSpace.adjoint_rankOne, one_mul, ← Complex.ofReal_exp,
      Complex.conj_ofReal, Real.rpow_def_of_pos hpos, mul_comm (p - 1)]
  have hW_norm : schattenNorm q W ≤ schattenNorm p T ^ (p / q) := by
    have hH_K : IsCompactOperator (holoSchmidtOp T M (p - 1) 1) :=
      (hasRankLe_finset_sum_rankOne _ _ _ _).isCompactOperator
    dsimp only [W]
    rw [schattenNorm_adjoint hH_K]
    have h1 := schattenNorm_holoSchmidtOp_le hT_K M (by linarith : 0 < p - 1) hq0
      (by simp : (0 : ℝ) < (1 : ℂ).re)
    have hmul : q * ((p - 1) * (1 : ℂ).re) = p := by
      simp only [Complex.one_re, mul_one]
      have h1' : q * (1 - p⁻¹) = 1 := by
        have : 1 - p⁻¹ = q⁻¹ := by linarith
        rw [this, mul_inv_cancel₀ hq0.ne']
      have h2' : p * (1 - p⁻¹) = p - 1 := by field_simp [hp0.ne']
      have h3' : q * (p - 1) = p * (q * (1 - p⁻¹)) := by rw [← h2']; ring
      rw [h3', h1', mul_one]
    rw [hmul] at h1
    have hsum_le : ∑ k ∈ activeIdx T M, singularValue T k ^ p ≤ schattenNorm p T ^ p := by
      rw [schattenNorm_rpow hp0 T]
      exact (hT.isSchatten hp0).2.sum_le_tsum (activeIdx T M)
        fun k _ => Real.rpow_nonneg (singularValue_nonneg T k) p
    calc schattenNorm q (holoSchmidtOp T M (p - 1) 1)
        ≤ (∑ k ∈ activeIdx T M, singularValue T k ^ p) ^ q⁻¹ := h1
      _ ≤ (schattenNorm p T ^ p) ^ q⁻¹ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singularValue_nonneg T k) p)
            hsum_le (inv_nonneg.mpr hq0.le)
      _ = schattenNorm p T ^ (p / q) := by
          rw [← Real.rpow_mul (schattenNorm_nonneg p T), div_eq_mul_inv]
  have hWT : W ∘L T = ∑ k ∈ activeIdx T M,
      ((singularValue T k ^ p : ℝ) : ℂ) •
        rankOne ℂ (schmidtRightVec T k) (schmidtRightVec T k) := by
    ext x
    have hT_eq : T = schmidtPartialSum T M := (schmidtPartialSum_eq_self_of_hasRankLe hT).symm
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hT_eq]
    conv_lhs => arg 1; rw [hW_eq]
    simp only [schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      rankOne_apply, map_sum, map_smul, Finset.smul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hsk_ne : singularValue T k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hsk_pos : 0 < singularValue T k := lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm hsk_ne)
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, norm_schmidtLeftVec_of_ne_zero hT_K hsk_ne]
      simp only [RCLike.ofReal_one, one_pow, mul_one, smul_smul]
      congr 1
      have hpow : singularValue T k ^ (p - 1) * singularValue T k = singularValue T k ^ p := by
        rw [← Real.rpow_add_one hsk_pos.ne', sub_add_cancel]
      rw [← hpow, Complex.ofReal_mul]; ring
    · intro j _ hjk
      rw [inner_schmidtLeftVec_eq_zero_of_ne hT_K hjk.symm]; simp
    · intro hnot; exact absurd (Finset.mem_range.mpr hkM) hnot
  have htr : opTrace (W ∘L T) = ((schattenNorm p T ^ p : ℝ) : ℂ) := by
    rw [hWT, opTrace_finset_sum _ _ fun k _ => ((hasRankLe_rankOne _ _).smul _).isSchatten zero_lt_one,
      schattenNorm_rpow hp0 T, tsum_eq_sum (s := activeIdx T M)]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hsk_ne : singularValue T k ≠ 0 := (Finset.mem_filter.mp hk).2
      rw [opTrace_smul ((hasRankLe_rankOne _ _).isSchatten zero_lt_one), opTrace_rankOne,
        inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hT_K hsk_ne]
      simp
    · intro k hk
      by_cases hkM : k < M
      · have hsk0 : singularValue T k = 0 := by
          by_contra hne
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkM, hne⟩)
        rw [hsk0, Real.zero_rpow hp0.ne']
      · rw [singularValue_eq_zero_of_hasRankLe hT (Nat.le_of_not_lt hkM), Real.zero_rpow hp0.ne']
  exact ⟨W, hW_rank, hW_norm, htr⟩

end ParallelogramAndHelpers

/-! ## Boas / Riesz–Thorin Complex Interpolation Engine (`1 < p < 2`) -/

section ComplexInterpolationClarkson

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Scaled holomorphic Schmidt family handling `T = 0` uniformly. -/
private noncomputable def holoScaledSchmidt (T : H₁ →L[ℂ] H₂) (M : ℕ) (s r : ℝ) (wSc wOp : ℂ) :
    H₁ →L[ℂ] H₂ :=
  if schattenNorm s T = 0 then 0
  else Complex.exp (wSc * ((r * Real.log (schattenNorm s T) : ℝ) : ℂ)) •
    holoSchmidtOp (((schattenNorm s T : ℂ)⁻¹) • T) M s wOp

private lemma holoScaledSchmidt_isTraceClass (T : H₁ →L[ℂ] H₂) (M : ℕ) (s r : ℝ) (wSc wOp : ℂ) :
    IsTraceClass (holoScaledSchmidt T M s r wSc wOp) := by
  unfold holoScaledSchmidt
  split_ifs
  · exact isTraceClass_zero
  · exact ((hasRankLe_finset_sum_rankOne _ _ _ _).smul _).isSchatten zero_lt_one

private lemma holoScaledSchmidt_isHilbertSchmidt (T : H₁ →L[ℂ] H₂) (M : ℕ) (s r : ℝ)
    (wSc wOp : ℂ) : IsHilbertSchmidt (holoScaledSchmidt T M s r wSc wOp) :=
  (holoScaledSchmidt_isTraceClass T M s r wSc wOp).isHilbertSchmidt

private lemma holoScaledSchmidt_eval {T : H₁ →L[ℂ] H₂} {M : ℕ} (hT : HasRankLe T M)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    holoScaledSchmidt T M s r ((r⁻¹ : ℝ) : ℂ) ((s⁻¹ : ℝ) : ℂ) = T := by
  unfold holoScaledSchmidt
  by_cases h0 : schattenNorm s T = 0
  · rw [ite_eq_left h0]
    exact ((schattenNorm_eq_zero_iff hs (hT.isSchatten hs)).mp h0).symm
  · rw [ite_eq_right h0]
    have hpos : 0 < schattenNorm s T := lt_of_le_of_ne (schattenNorm_nonneg s T) (Ne.symm h0)
    have hTs : HasRankLe (((schattenNorm s T : ℂ)⁻¹) • T) M := hT.smul ((schattenNorm s T : ℂ)⁻¹)
    rw [holoSchmidtOp_eq_schmidtPartialSum _ M (mul_inv_cancel₀ hs.ne'),
      schmidtPartialSum_eq_self_of_hasRankLe hTs, smul_smul]
    have hexp : Complex.exp (((r⁻¹ : ℝ) : ℂ) * ((r * Real.log (schattenNorm s T) : ℝ) : ℂ)) =
        (schattenNorm s T : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 1
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, Real.exp_log hpos]
    rw [hexp, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul]

private lemma norm_holoScaledSchmidt_le {T : H₁ →L[ℂ] H₂} {M : ℕ} (hT : HasRankLe T M)
    {s r : ℝ} {wSc wOp : ℂ} (hwOp : wOp.re = 0) :
    ‖holoScaledSchmidt T M s r wSc wOp‖ ≤ schattenNorm s T ^ (r * wSc.re) := by
  unfold holoScaledSchmidt
  by_cases h0 : schattenNorm s T = 0
  · rw [ite_eq_left h0, norm_zero]
    exact Real.rpow_nonneg (schattenNorm_nonneg s T) _
  · rw [ite_eq_right h0]
    have hpos : 0 < schattenNorm s T := lt_of_le_of_ne (schattenNorm_nonneg s T) (Ne.symm h0)
    have hTs : HasRankLe (((schattenNorm s T : ℂ)⁻¹) • T) M := hT.smul ((schattenNorm s T : ℂ)⁻¹)
    rw [norm_smul, Complex.norm_exp]
    have hre : (wSc * ((r * Real.log (schattenNorm s T) : ℝ) : ℂ)).re =
        (r * wSc.re) * Real.log (schattenNorm s T) := by simp; ring
    rw [hre, mul_comm (r * wSc.re), ← Real.rpow_def_of_pos hpos]
    have hop := norm_holoSchmidtOp_le_one hTs.isCompactOperator M s hwOp
    exact (mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg hpos.le _)).trans_eq (mul_one _)

private lemma activeIdx_unit_sum_le_one {T : H₁ →L[ℂ] H₂} {M : ℕ} (hT : HasRankLe T M)
    {s : ℝ} (hs : 0 < s) (hpos : 0 < schattenNorm s T) :
    ∑ k ∈ activeIdx (((schattenNorm s T : ℂ)⁻¹) • T) M,
      singularValue (((schattenNorm s T : ℂ)⁻¹) • T) k ^ s ≤ 1 := by
  have hTs : HasRankLe (((schattenNorm s T : ℂ)⁻¹) • T) M := hT.smul _
  have hnorm1 : schattenNorm s (((schattenNorm s T : ℂ)⁻¹) • T) = 1 := by
    rw [schattenNorm_smul hs hT.isCompactOperator, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
  have h1 := (hTs.isSchatten hs).2.sum_le_tsum (activeIdx (((schattenNorm s T : ℂ)⁻¹) • T) M)
    fun k _ => Real.rpow_nonneg (singularValue_nonneg _ k) s
  rwa [← schattenNorm_rpow hs _, hnorm1, Real.one_rpow] at h1

private lemma traceNorm_holoScaledSchmidt_le {T : H₁ →L[ℂ] H₂} {M : ℕ} (hT : HasRankLe T M)
    {s r : ℝ} (hs : 0 < s) {wSc wOp : ℂ} (hwOp : wOp.re = 1) :
    traceNorm (holoScaledSchmidt T M s r wSc wOp) ≤ schattenNorm s T ^ (r * wSc.re) := by
  unfold holoScaledSchmidt
  by_cases h0 : schattenNorm s T = 0
  · rw [ite_eq_left h0, traceNorm_zero]; exact Real.rpow_nonneg (schattenNorm_nonneg s T) _
  · rw [ite_eq_right h0]
    have hpos : 0 < schattenNorm s T := lt_of_le_of_ne (schattenNorm_nonneg s T) (Ne.symm h0)
    have hTs : HasRankLe (((schattenNorm s T : ℂ)⁻¹) • T) M := hT.smul _
    have hK : IsCompactOperator (holoSchmidtOp (((schattenNorm s T : ℂ)⁻¹) • T) M s wOp) :=
      (hasRankLe_finset_sum_rankOne _ _ _ _).isCompactOperator
    rw [traceNorm, schattenNorm_smul zero_lt_one hK,
      Complex.norm_exp, show (wSc * ((r * Real.log (schattenNorm s T) : ℝ) : ℂ)).re =
        (r * wSc.re) * Real.log (schattenNorm s T) by simp; ring,
      mul_comm (r * wSc.re), ← Real.rpow_def_of_pos hpos]
    have htr : traceNorm (holoSchmidtOp (((schattenNorm s T : ℂ)⁻¹) • T) M s wOp) ≤ 1 :=
      (traceNorm_holoSchmidtOp_le hTs.isCompactOperator M s hwOp).trans
        (activeIdx_unit_sum_le_one hT hs hpos)
    exact (mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg hpos.le _)).trans_eq (mul_one _)

private lemma hsNorm_holoScaledSchmidt_le {T : H₁ →L[ℂ] H₂} {M : ℕ} (hT : HasRankLe T M)
    {s r : ℝ} (hs : 0 < s) {wSc wOp : ℂ} (hwOp : wOp.re = 1 / 2) :
    hsNorm (holoScaledSchmidt T M s r wSc wOp) ≤ schattenNorm s T ^ (r * wSc.re) := by
  unfold holoScaledSchmidt
  by_cases h0 : schattenNorm s T = 0
  · rw [ite_eq_left h0, hsNorm_zero]; exact Real.rpow_nonneg (schattenNorm_nonneg s T) _
  · rw [ite_eq_right h0]
    have hpos : 0 < schattenNorm s T := lt_of_le_of_ne (schattenNorm_nonneg s T) (Ne.symm h0)
    have hTs : HasRankLe (((schattenNorm s T : ℂ)⁻¹) • T) M := hT.smul _
    have hK : IsCompactOperator (holoSchmidtOp (((schattenNorm s T : ℂ)⁻¹) • T) M s wOp) :=
      (hasRankLe_finset_sum_rankOne _ _ _ _).isCompactOperator
    rw [hsNorm, schattenNorm_smul (by norm_num) hK,
      Complex.norm_exp, show (wSc * ((r * Real.log (schattenNorm s T) : ℝ) : ℂ)).re =
        (r * wSc.re) * Real.log (schattenNorm s T) by simp; ring,
      mul_comm (r * wSc.re), ← Real.rpow_def_of_pos hpos]
    have hhs : schattenNorm 2 (holoSchmidtOp (((schattenNorm s T : ℂ)⁻¹) • T) M s wOp) ≤ 1 := by
      have h1 := schattenNorm_holoSchmidtOp_le hTs.isCompactOperator M hs (by norm_num : (0 : ℝ) < 2)
        (by linarith : 0 < wOp.re)
      rw [hwOp, show (2 : ℝ) * (s * (1 / 2)) = s by ring] at h1
      exact h1.trans (Real.rpow_le_one (Finset.sum_nonneg fun k _ =>
        Real.rpow_nonneg (singularValue_nonneg _ k) s) (activeIdx_unit_sum_le_one hT hs hpos) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hhs (Real.rpow_nonneg hpos.le _)).trans_eq (mul_one _)

private lemma exists_exp_sum_opTrace_holoScaledSchmidt
    (X : H₂ →L[ℂ] H₁) (Y : H₁ →L[ℂ] H₂) (M₁ M₂ : ℕ) (p q : ℝ) :
    ∃ (s : Finset (ℕ × ℕ)) (coeff : ℕ × ℕ → ℂ) (rate : ℕ × ℕ → ℝ),
      ∀ z : ℂ,
        opTrace (holoScaledSchmidt X M₁ q p ((1 + z) / 2) ((1 - z) / 2) ∘L
            holoScaledSchmidt Y M₂ p p ((1 + z) / 2) ((1 + z) / 2)) =
          ∑ a ∈ s, coeff a * Complex.exp (z * (rate a : ℂ)) := by
  by_cases hX0 : schattenNorm q X = 0
  · refine ⟨∅, fun _ => 0, fun _ => 0, fun z => ?_⟩
    simp [holoScaledSchmidt, hX0]
  by_cases hY0 : schattenNorm p Y = 0
  · refine ⟨∅, fun _ => 0, fun _ => 0, fun z => ?_⟩
    simp [holoScaledSchmidt, hY0]
  let X' := ((schattenNorm q X : ℂ)⁻¹) • X
  let Y' := ((schattenNorm p Y : ℂ)⁻¹) • Y
  let aX : ℝ := p * Real.log (schattenNorm q X) / 2
  let aY : ℝ := p * Real.log (schattenNorm p Y) / 2
  let bX : ℕ → ℝ := fun i => q * Real.log (singularValue X' i) / 2
  let bY : ℕ → ℝ := fun j => p * Real.log (singularValue Y' j) / 2
  refine ⟨activeIdx X' M₁ ×ˢ activeIdx Y' M₂,
    fun ij => Complex.exp (((aX + aY + bX ij.1 + bY ij.2 : ℝ) : ℂ)) *
      ⟪schmidtRightVec Y' ij.2, schmidtLeftVec X' ij.1⟫_ℂ *
      ⟪schmidtRightVec X' ij.1, schmidtLeftVec Y' ij.2⟫_ℂ,
    fun ij => aX + aY - bX ij.1 + bY ij.2,
    fun z => ?_⟩
  have hcomp : holoScaledSchmidt X M₁ q p ((1 + z) / 2) ((1 - z) / 2) ∘L
        holoScaledSchmidt Y M₂ p p ((1 + z) / 2) ((1 + z) / 2) =
      ∑ ij ∈ activeIdx X' M₁ ×ˢ activeIdx Y' M₂,
        (Complex.exp (((aX + aY + bX ij.1 + bY ij.2 : ℝ) : ℂ)) *
          ⟪schmidtRightVec X' ij.1, schmidtLeftVec Y' ij.2⟫_ℂ *
          Complex.exp (z * ((aX + aY - bX ij.1 + bY ij.2 : ℝ) : ℂ))) •
          rankOne ℂ (schmidtLeftVec X' ij.1) (schmidtRightVec Y' ij.2) := by
    ext x
    simp only [holoScaledSchmidt, ite_eq_right hX0, ite_eq_right hY0, holoSchmidtOp,
      ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, rankOne_apply,
      map_sum, map_smul, Finset.sum_product, Finset.smul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul]
    congr 1
    have hexp :
        Complex.exp ((1 + z) / 2 * ((p * Real.log (schattenNorm q X) : ℝ) : ℂ)) *
        Complex.exp ((1 - z) / 2 * ((q * Real.log (singularValue X' i) : ℝ) : ℂ)) *
        Complex.exp ((1 + z) / 2 * ((p * Real.log (schattenNorm p Y) : ℝ) : ℂ)) *
        Complex.exp ((1 + z) / 2 * ((p * Real.log (singularValue Y' j) : ℝ) : ℂ)) =
        Complex.exp (((aX + aY + bX i + bY j : ℝ) : ℂ)) *
        Complex.exp (z * ((aX + aY - bX i + bY j : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [aX, aY, bX, bY]; push_cast; ring
    trans (Complex.exp ((1 + z) / 2 * ((p * Real.log (schattenNorm q X) : ℝ) : ℂ)) *
        Complex.exp ((1 - z) / 2 * ((q * Real.log (singularValue X' i) : ℝ) : ℂ)) *
        Complex.exp ((1 + z) / 2 * ((p * Real.log (schattenNorm p Y) : ℝ) : ℂ)) *
        Complex.exp ((1 + z) / 2 * ((p * Real.log (singularValue Y' j) : ℝ) : ℂ))) *
        (⟪schmidtRightVec X' i, schmidtLeftVec Y' j⟫_ℂ * ⟪schmidtRightVec Y' j, x⟫_ℂ)
    · ring
    · rw [hexp]; ring
  rw [hcomp, opTrace_finset_sum _ _ fun _ _ => ((hasRankLe_rankOne _ _).smul _).isSchatten zero_lt_one]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [opTrace_smul ((hasRankLe_rankOne _ _).isSchatten zero_lt_one), opTrace_rankOne]
  ring

/-- **Core Interpolated Pairing Bound (`1 < p < 2`, `p⁻¹ + q⁻¹ = 1`):**
For finite-rank `A, B : H₁ →L[ℂ] H₂` and `C, D : H₂ →L[ℂ] H₁`,
`‖opTrace (C ∘L (A + B)) + opTrace (D ∘L (A - B))‖ ≤
  2^{1/q} * (‖C‖_q^p + ‖D‖_q^p)^{1/p} * (‖A‖_p^p + ‖B‖_p^p)^{1/p}`. -/
theorem norm_clarkson_pairing_le_of_lt_two
    {A B : H₁ →L[ℂ] H₂} {C D : H₂ →L[ℂ] H₁} {M₁ M₂ : ℕ}
    (hA : HasRankLe A M₁) (hB : HasRankLe B M₁)
    (hC : HasRankLe C M₂) (hD : HasRankLe D M₂)
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    ‖opTrace (C ∘L (A + B)) + opTrace (D ∘L (A - B))‖ ≤
      (2 : ℝ) ^ q⁻¹ *
        (schattenNorm q C ^ p + schattenNorm q D ^ p) ^ p⁻¹ *
        (schattenNorm p A ^ p + schattenNorm p B ^ p) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let N_AB : ℝ := (schattenNorm p A ^ p + schattenNorm p B ^ p) ^ p⁻¹
  let N_CD : ℝ := (schattenNorm q C ^ p + schattenNorm q D ^ p) ^ p⁻¹
  have hAB_nn : 0 ≤ schattenNorm p A ^ p + schattenNorm p B ^ p :=
    add_nonneg (Real.rpow_nonneg (schattenNorm_nonneg p A) p)
      (Real.rpow_nonneg (schattenNorm_nonneg p B) p)
  have hCD_nn : 0 ≤ schattenNorm q C ^ p + schattenNorm q D ^ p :=
    add_nonneg (Real.rpow_nonneg (schattenNorm_nonneg q C) p)
      (Real.rpow_nonneg (schattenNorm_nonneg q D) p)
  by_cases hAB0 : schattenNorm p A ^ p + schattenNorm p B ^ p = 0
  · have hA0 : A = 0 := (schattenNorm_eq_zero_iff hp0 (hA.isSchatten hp0)).mp <|
      (Real.rpow_eq_zero (schattenNorm_nonneg p A) hp0.ne').mp (by
        linarith [Real.rpow_nonneg (schattenNorm_nonneg p A) p,
          Real.rpow_nonneg (schattenNorm_nonneg p B) p])
    have hB0 : B = 0 := (schattenNorm_eq_zero_iff hp0 (hB.isSchatten hp0)).mp <|
      (Real.rpow_eq_zero (schattenNorm_nonneg p B) hp0.ne').mp (by
        linarith [Real.rpow_nonneg (schattenNorm_nonneg p A) p,
          Real.rpow_nonneg (schattenNorm_nonneg p B) p])
    subst hA0; subst hB0
    simp [schattenNorm_zero hp0, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
  by_cases hCD0 : schattenNorm q C ^ p + schattenNorm q D ^ p = 0
  · have hC0 : C = 0 := (schattenNorm_eq_zero_iff hq0 (hC.isSchatten hq0)).mp <|
      (Real.rpow_eq_zero (schattenNorm_nonneg q C) hp0.ne').mp (by
        linarith [Real.rpow_nonneg (schattenNorm_nonneg q C) p,
          Real.rpow_nonneg (schattenNorm_nonneg q D) p])
    have hD0 : D = 0 := (schattenNorm_eq_zero_iff hq0 (hD.isSchatten hq0)).mp <|
      (Real.rpow_eq_zero (schattenNorm_nonneg q D) hp0.ne').mp (by
        linarith [Real.rpow_nonneg (schattenNorm_nonneg q C) p,
          Real.rpow_nonneg (schattenNorm_nonneg q D) p])
    subst hC0; subst hD0
    simp [schattenNorm_zero hq0, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
  have hAB_pos : 0 < schattenNorm p A ^ p + schattenNorm p B ^ p :=
    lt_of_le_of_ne hAB_nn (Ne.symm hAB0)
  have hCD_pos : 0 < schattenNorm q C ^ p + schattenNorm q D ^ p :=
    lt_of_le_of_ne hCD_nn (Ne.symm hCD0)
  have hNAB_pos : 0 < N_AB := Real.rpow_pos_of_pos hAB_pos p⁻¹
  have hNCD_pos : 0 < N_CD := Real.rpow_pos_of_pos hCD_pos p⁻¹
  let A' := ((N_AB : ℂ)⁻¹) • A
  let B' := ((N_AB : ℂ)⁻¹) • B
  let C' := ((N_CD : ℂ)⁻¹) • C
  let D' := ((N_CD : ℂ)⁻¹) • D
  have hA'r : HasRankLe A' M₁ := hA.smul _
  have hB'r : HasRankLe B' M₁ := hB.smul _
  have hC'r : HasRankLe C' M₂ := hC.smul _
  have hD'r : HasRankLe D' M₂ := hD.smul _
  have hsumAB' : schattenNorm p A' ^ p + schattenNorm p B' ^ p = 1 := by
    rw [schattenNorm_smul hp0 hA.isCompactOperator, schattenNorm_smul hp0 hB.isCompactOperator,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hNAB_pos.le,
      Real.mul_rpow (inv_nonneg.mpr hNAB_pos.le) (schattenNorm_nonneg p A),
      Real.mul_rpow (inv_nonneg.mpr hNAB_pos.le) (schattenNorm_nonneg p B),
      ← mul_add, Real.inv_rpow hNAB_pos.le,
      show N_AB ^ p = schattenNorm p A ^ p + schattenNorm p B ^ p by
        dsimp only [N_AB]; rw [← Real.rpow_mul hAB_nn, inv_mul_cancel₀ hp0.ne', Real.rpow_one],
      inv_mul_cancel₀ hAB_pos.ne']
  have hsumCD' : schattenNorm q C' ^ p + schattenNorm q D' ^ p = 1 := by
    rw [schattenNorm_smul hq0 hC.isCompactOperator, schattenNorm_smul hq0 hD.isCompactOperator,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hNCD_pos.le,
      Real.mul_rpow (inv_nonneg.mpr hNCD_pos.le) (schattenNorm_nonneg q C),
      Real.mul_rpow (inv_nonneg.mpr hNCD_pos.le) (schattenNorm_nonneg q D),
      ← mul_add, Real.inv_rpow hNCD_pos.le,
      show N_CD ^ p = schattenNorm q C ^ p + schattenNorm q D ^ p by
        dsimp only [N_CD]; rw [← Real.rpow_mul hCD_nn, inv_mul_cancel₀ hp0.ne', Real.rpow_one],
      inv_mul_cancel₀ hCD_pos.ne']
  let Az : ℂ → H₁ →L[ℂ] H₂ := fun z => holoScaledSchmidt A' M₁ p p ((1 + z) / 2) ((1 + z) / 2)
  let Bz : ℂ → H₁ →L[ℂ] H₂ := fun z => holoScaledSchmidt B' M₁ p p ((1 + z) / 2) ((1 + z) / 2)
  let Cz : ℂ → H₂ →L[ℂ] H₁ := fun z => holoScaledSchmidt C' M₂ q p ((1 + z) / 2) ((1 - z) / 2)
  let Dz : ℂ → H₂ →L[ℂ] H₁ := fun z => holoScaledSchmidt D' M₂ q p ((1 + z) / 2) ((1 - z) / 2)
  let F : ℂ → ℂ := fun z =>
    Complex.exp (-((1 - z) / 2) * (Real.log 2 : ℂ)) *
      (opTrace (Cz z ∘L (Az z + Bz z)) + opTrace (Dz z ∘L (Az z - Bz z)))
  obtain ⟨s1, c1, r1, h1⟩ := exists_exp_sum_opTrace_holoScaledSchmidt C' A' M₂ M₁ p q
  obtain ⟨s2, c2, r2, h2⟩ := exists_exp_sum_opTrace_holoScaledSchmidt C' B' M₂ M₁ p q
  obtain ⟨s3, c3, r3, h3⟩ := exists_exp_sum_opTrace_holoScaledSchmidt D' A' M₂ M₁ p q
  obtain ⟨s4, c4, r4, h4⟩ := exists_exp_sum_opTrace_holoScaledSchmidt D' B' M₂ M₁ p q
  let S : Finset ((ℕ × ℕ ⊕ ℕ × ℕ) ⊕ (ℕ × ℕ ⊕ ℕ × ℕ)) :=
    (s1.disjSum s2).disjSum (s3.disjSum s4)
  let coeff : ((ℕ × ℕ ⊕ ℕ × ℕ) ⊕ (ℕ × ℕ ⊕ ℕ × ℕ)) → ℂ :=
    Sum.elim
      (Sum.elim (fun a => Complex.exp (-(Real.log 2 / 2 : ℝ) : ℂ) * c1 a)
                (fun a => Complex.exp (-(Real.log 2 / 2 : ℝ) : ℂ) * c2 a))
      (Sum.elim (fun a => Complex.exp (-(Real.log 2 / 2 : ℝ) : ℂ) * c3 a)
                (fun a => -(Complex.exp (-(Real.log 2 / 2 : ℝ) : ℂ) * c4 a)))
  let rate : ((ℕ × ℕ ⊕ ℕ × ℕ) ⊕ (ℕ × ℕ ⊕ ℕ × ℕ)) → ℝ :=
    Sum.elim
      (Sum.elim (fun a => Real.log 2 / 2 + r1 a) (fun a => Real.log 2 / 2 + r2 a))
      (Sum.elim (fun a => Real.log 2 / 2 + r3 a) (fun a => Real.log 2 / 2 + r4 a))
  have hF_eq : ∀ z : ℂ, F z = ∑ a ∈ S, coeff a * Complex.exp (z * (rate a : ℂ)) := fun z => by
    have hsplit : opTrace (Cz z ∘L (Az z + Bz z)) + opTrace (Dz z ∘L (Az z - Bz z)) =
        opTrace (Cz z ∘L Az z) + opTrace (Cz z ∘L Bz z) +
          (opTrace (Dz z ∘L Az z) - opTrace (Dz z ∘L Bz z)) := by
      have hCA : IsTraceClass (Cz z ∘L Az z) := (holoScaledSchmidt_isTraceClass _ _ _ _ _ _).comp_left _
      have hCB : IsTraceClass (Cz z ∘L Bz z) := (holoScaledSchmidt_isTraceClass _ _ _ _ _ _).comp_left _
      have hDA : IsTraceClass (Dz z ∘L Az z) := (holoScaledSchmidt_isTraceClass _ _ _ _ _ _).comp_left _
      have hDB : IsTraceClass (Dz z ∘L Bz z) := (holoScaledSchmidt_isTraceClass _ _ _ _ _ _).comp_left _
      have hadd1 : Cz z ∘L (Az z + Bz z) = Cz z ∘L Az z + Cz z ∘L Bz z := by ext x; simp
      have hsub1 : Dz z ∘L (Az z - Bz z) = Dz z ∘L Az z + (-1 : ℂ) • (Dz z ∘L Bz z) := by
        ext x; simp [sub_eq_add_neg]
      rw [hadd1, hsub1, opTrace_add hCA hCB, opTrace_add hDA (hDB.smul (-1)),
        opTrace_smul hDB (-1)]
      ring
    have hexp_fac : ∀ (r : ℝ),
        Complex.exp (-((1 - z) / 2) * (Real.log 2 : ℂ)) * Complex.exp (z * (r : ℂ)) =
          Complex.exp (-(Real.log 2 / 2 : ℝ) : ℂ) *
            Complex.exp (z * ((Real.log 2 / 2 + r : ℝ) : ℂ)) := fun r => by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [F, S, coeff, rate]
    rw [hsplit, h1 z, h2 z, h3 z, h4 z, Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_add, mul_sub, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_; rw [mul_left_comm, hexp_fac]; ring
      · refine Finset.sum_congr rfl fun a _ => ?_; rw [mul_left_comm, hexp_fac]; ring
    · rw [sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_; rw [mul_left_comm, hexp_fac]; ring
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_; rw [mul_left_comm, hexp_fac]; ring
  have hbd0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ 1 := by
    intro z hz
    have hre_p : ((1 + z) / 2).re = 1 / 2 := by simp [hz]
    have hre_m : ((1 - z) / 2).re = 1 / 2 := by simp [hz]
    have hpref : ‖Complex.exp (-((1 - z) / 2) * (Real.log 2 : ℂ))‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_exp]
      have hre : (-((1 - z) / 2) * (Real.log 2 : ℂ)).re = -(1 / 2) * Real.log 2 := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.neg_re, hre_m]
      rw [hre, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hp_half : p * ((1 + z) / 2).re = p / 2 := by rw [hre_p]; ring
    have hA_hs : hsNorm (Az z) ≤ schattenNorm p A' ^ (p / 2) :=
      (hsNorm_holoScaledSchmidt_le (r := p) (wSc := (1 + z) / 2) hA'r hp0 hre_p).trans_eq
        (congrArg (schattenNorm p A' ^ ·) hp_half)
    have hB_hs : hsNorm (Bz z) ≤ schattenNorm p B' ^ (p / 2) :=
      (hsNorm_holoScaledSchmidt_le (r := p) (wSc := (1 + z) / 2) hB'r hp0 hre_p).trans_eq
        (congrArg (schattenNorm p B' ^ ·) hp_half)
    have hC_hs : hsNorm (Cz z) ≤ schattenNorm q C' ^ (p / 2) :=
      (hsNorm_holoScaledSchmidt_le (r := p) (wSc := (1 + z) / 2) hC'r hq0 hre_m).trans_eq
        (congrArg (schattenNorm q C' ^ ·) hp_half)
    have hD_hs : hsNorm (Dz z) ≤ schattenNorm q D' ^ (p / 2) :=
      (hsNorm_holoScaledSchmidt_le (r := p) (wSc := (1 + z) / 2) hD'r hq0 hre_m).trans_eq
        (congrArg (schattenNorm q D' ^ ·) hp_half)
    have hsq_rpow : ∀ (x : ℝ), 0 ≤ x → (x ^ (p / 2)) ^ 2 = x ^ p := fun x hx => by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, show p / 2 * ((2 : ℕ) : ℝ) = p by push_cast; ring]
    have hsumAB_hs : hsNorm (Az z) ^ 2 + hsNorm (Bz z) ^ 2 ≤ 1 := by
      linarith only [hsumAB',
        (pow_le_pow_left₀ (hsNorm_nonneg _) hA_hs 2).trans_eq (hsq_rpow _ (schattenNorm_nonneg p A')),
        (pow_le_pow_left₀ (hsNorm_nonneg _) hB_hs 2).trans_eq (hsq_rpow _ (schattenNorm_nonneg p B'))]
    have hsumCD_hs : hsNorm (Cz z) ^ 2 + hsNorm (Dz z) ^ 2 ≤ 1 := by
      linarith only [hsumCD',
        (pow_le_pow_left₀ (hsNorm_nonneg _) hC_hs 2).trans_eq (hsq_rpow _ (schattenNorm_nonneg q C')),
        (pow_le_pow_left₀ (hsNorm_nonneg _) hD_hs 2).trans_eq (hsq_rpow _ (schattenNorm_nonneg q D'))]
    have hAz_hs := holoScaledSchmidt_isHilbertSchmidt A' M₁ p p ((1 + z) / 2) ((1 + z) / 2)
    have hBz_hs := holoScaledSchmidt_isHilbertSchmidt B' M₁ p p ((1 + z) / 2) ((1 + z) / 2)
    have hCz_hs := holoScaledSchmidt_isHilbertSchmidt C' M₂ q p ((1 + z) / 2) ((1 - z) / 2)
    have hDz_hs := holoScaledSchmidt_isHilbertSchmidt D' M₂ q p ((1 + z) / 2) ((1 - z) / 2)
    have hpara := hsNorm_parallelogram_law hAz_hs hBz_hs
    have htr1 : ‖opTrace (Cz z ∘L (Az z + Bz z))‖ ≤ hsNorm (Cz z) * hsNorm (Az z + Bz z) :=
      norm_opTrace_comp_le_schattenNorm_mul (by norm_num) (by norm_num) (by norm_num)
        hCz_hs (hAz_hs.add hBz_hs)
    have htr2 : ‖opTrace (Dz z ∘L (Az z - Bz z))‖ ≤ hsNorm (Dz z) * hsNorm (Az z - Bz z) :=
      norm_opTrace_comp_le_schattenNorm_mul (by norm_num) (by norm_num) (by norm_num)
        hDz_hs (hAz_hs.sub hBz_hs)
    have hcs : hsNorm (Cz z) * hsNorm (Az z + Bz z) + hsNorm (Dz z) * hsNorm (Az z - Bz z) ≤
        Real.sqrt 2 := by
      set u1 := hsNorm (Cz z); set u2 := hsNorm (Dz z)
      set v1 := hsNorm (Az z + Bz z); set v2 := hsNorm (Az z - Bz z)
      have hsq : (u1 * v1 + u2 * v2) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
        have hid : (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) - (u1 * v1 + u2 * v2) ^ 2 =
            (u1 * v2 - u2 * v1) ^ 2 := by ring
        linarith only [hid, sq_nonneg (u1 * v2 - u2 * v1)]
      have hv_le : v1 ^ 2 + v2 ^ 2 ≤ 2 := by linarith only [hpara, hsumAB_hs]
      have hrhs : (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) ≤ 2 :=
        (mul_le_mul hsumCD_hs hv_le (by positivity) zero_le_one).trans_eq (one_mul 2)
      have hsq2 : (u1 * v1 + u2 * v2) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; exact hsq.trans hrhs
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg 2) hsq2
    have hnorm_inner : ‖opTrace (Cz z ∘L (Az z + Bz z)) + opTrace (Dz z ∘L (Az z - Bz z))‖ ≤
        Real.sqrt 2 := (norm_add_le _ _).trans ((add_le_add htr1 htr2).trans hcs)
    dsimp only [F]; rw [norm_mul, hpref]
    have hsqrt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    exact (mul_le_mul_of_nonneg_left hnorm_inner (Real.rpow_nonneg (by norm_num) _)).trans_eq hsqrt
  have hbd1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ 1 := by
    intro z hz
    have hre_p : ((1 + z) / 2).re = 1 := by simp [hz]
    have hre_m : ((1 - z) / 2).re = 0 := by simp [hz]
    have hpref : ‖Complex.exp (-((1 - z) / 2) * (Real.log 2 : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-((1 - z) / 2) * (Real.log 2 : ℂ)).re = 0 := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.neg_re, hre_m, neg_zero, zero_mul]
      rw [hre, Real.exp_zero]
    have hp_one : p * ((1 + z) / 2).re = p := by rw [hre_p, mul_one]
    have hA_tr : traceNorm (Az z) ≤ schattenNorm p A' ^ p :=
      (traceNorm_holoScaledSchmidt_le (r := p) (wSc := (1 + z) / 2) hA'r hp0 hre_p).trans_eq
        (congrArg (schattenNorm p A' ^ ·) hp_one)
    have hB_tr : traceNorm (Bz z) ≤ schattenNorm p B' ^ p :=
      (traceNorm_holoScaledSchmidt_le (r := p) (wSc := (1 + z) / 2) hB'r hp0 hre_p).trans_eq
        (congrArg (schattenNorm p B' ^ ·) hp_one)
    have hC_op : ‖Cz z‖ ≤ schattenNorm q C' ^ p :=
      (norm_holoScaledSchmidt_le (s := q) (r := p) (wSc := (1 + z) / 2) hC'r hre_m).trans_eq
        (congrArg (schattenNorm q C' ^ ·) hp_one)
    have hD_op : ‖Dz z‖ ≤ schattenNorm q D' ^ p :=
      (norm_holoScaledSchmidt_le (s := q) (r := p) (wSc := (1 + z) / 2) hD'r hre_m).trans_eq
        (congrArg (schattenNorm q D' ^ ·) hp_one)
    have hAz_tc := holoScaledSchmidt_isTraceClass A' M₁ p p ((1 + z) / 2) ((1 + z) / 2)
    have hBz_tc := holoScaledSchmidt_isTraceClass B' M₁ p p ((1 + z) / 2) ((1 + z) / 2)
    have hplus_tr : traceNorm (Az z + Bz z) ≤ 1 := by
      calc traceNorm (Az z + Bz z) ≤ traceNorm (Az z) + traceNorm (Bz z) :=
            schattenNorm_add_le le_rfl hAz_tc hBz_tc
        _ ≤ schattenNorm p A' ^ p + schattenNorm p B' ^ p := add_le_add hA_tr hB_tr
        _ = 1 := hsumAB'
    have hminus_tr : traceNorm (Az z - Bz z) ≤ 1 := by
      calc traceNorm (Az z - Bz z) ≤ traceNorm (Az z) + traceNorm (Bz z) :=
            schattenNorm_sub_le le_rfl hAz_tc hBz_tc
        _ ≤ schattenNorm p A' ^ p + schattenNorm p B' ^ p := add_le_add hA_tr hB_tr
        _ = 1 := hsumAB'
    have htr1 : ‖opTrace (Cz z ∘L (Az z + Bz z))‖ ≤ ‖Cz z‖ :=
      (norm_opTrace_comp_le (hAz_tc.add hBz_tc) (Cz z)).trans
        ((mul_le_mul_of_nonneg_left hplus_tr (norm_nonneg _)).trans_eq (mul_one _))
    have htr2 : ‖opTrace (Dz z ∘L (Az z - Bz z))‖ ≤ ‖Dz z‖ :=
      (norm_opTrace_comp_le (hAz_tc.sub hBz_tc) (Dz z)).trans
        ((mul_le_mul_of_nonneg_left hminus_tr (norm_nonneg _)).trans_eq (mul_one _))
    dsimp only [F]
    rw [norm_mul, hpref, one_mul]
    calc ‖opTrace (Cz z ∘L (Az z + Bz z)) + opTrace (Dz z ∘L (Az z - Bz z))‖
        ≤ ‖opTrace (Cz z ∘L (Az z + Bz z))‖ + ‖opTrace (Dz z ∘L (Az z - Bz z))‖ := norm_add_le _ _
      _ ≤ ‖Cz z‖ + ‖Dz z‖ := add_le_add htr1 htr2
      _ ≤ schattenNorm q C' ^ p + schattenNorm q D' ^ p := add_le_add hC_op hD_op
      _ = 1 := hsumCD'
  let θ : ℝ := 2 / p - 1
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; rw [sub_nonneg, one_le_div hp0]; linarith
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]; rw [sub_le_iff_le_add]; norm_num
    rw [div_le_iff₀ hp0]; linarith
  have hF_θ : ‖F (θ : ℂ)‖ ≤ 1 := by
    rw [hF_eq (θ : ℂ)]
    refine norm_le_of_vertical_strip_exp_sum S coeff rate
      (fun z hz => by rw [← hF_eq z]; exact hbd0 z hz)
      (fun z hz => by rw [← hF_eq z]; exact hbd1 z hz)
      (by simpa using hθ0) (by simpa using hθ1)
  have h1p : ((1 + (θ : ℂ)) / 2) = ((p⁻¹ : ℝ) : ℂ) := by
    dsimp only [θ]; push_cast; field_simp [hp0.ne']; ring
  have h1m : ((1 - (θ : ℂ)) / 2) = ((q⁻¹ : ℝ) : ℂ) := by
    have hq_eq : (1 - θ) / 2 = q⁻¹ := by
      dsimp only [θ]; linarith [show (1 - (2 / p - 1)) / 2 = 1 - p⁻¹ by field_simp [hp0.ne']; ring]
    rw [← hq_eq]; push_cast; rfl
  dsimp only [F] at hF_θ
  rw [show Az (θ : ℂ) = A' from by dsimp only [Az]; rw [h1p]; exact holoScaledSchmidt_eval hA'r hp0 hp0,
    show Bz (θ : ℂ) = B' from by dsimp only [Bz]; rw [h1p]; exact holoScaledSchmidt_eval hB'r hp0 hp0,
    show Cz (θ : ℂ) = C' from by dsimp only [Cz]; rw [h1p, h1m]; exact holoScaledSchmidt_eval hC'r hq0 hp0,
    show Dz (θ : ℂ) = D' from by dsimp only [Dz]; rw [h1p, h1m]; exact holoScaledSchmidt_eval hD'r hq0 hp0,
    h1m, norm_mul, Complex.norm_exp] at hF_θ
  have hpref_θ : Real.exp ((-((q⁻¹ : ℝ) : ℂ) * (Real.log 2 : ℂ)).re) = ((2 : ℝ) ^ q⁻¹)⁻¹ := by
    have hre : (-((q⁻¹ : ℝ) : ℂ) * (Real.log 2 : ℂ)).re = -(q⁻¹ * Real.log 2) := by
      rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, neg_mul]
    rw [hre, Real.exp_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hpref_θ] at hF_θ
  have hunit_bd : ‖opTrace (C' ∘L (A' + B')) + opTrace (D' ∘L (A' - B'))‖ ≤ (2 : ℝ) ^ q⁻¹ := by
    have h2pos : 0 < (2 : ℝ) ^ q⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_left hF_θ h2pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul, mul_one] at hmul
    exact hmul
  have hscale : opTrace (C' ∘L (A' + B')) + opTrace (D' ∘L (A' - B')) =
      ((N_CD : ℂ)⁻¹ * (N_AB : ℂ)⁻¹) *
        (opTrace (C ∘L (A + B)) + opTrace (D ∘L (A - B))) := by
    have h1' : C' ∘L (A' + B') = ((N_CD : ℂ)⁻¹ * (N_AB : ℂ)⁻¹) • (C ∘L (A + B)) := by
      ext x; simp [A', B', C', smul_add, smul_smul, mul_comm]
    have h2' : D' ∘L (A' - B') = ((N_CD : ℂ)⁻¹ * (N_AB : ℂ)⁻¹) • (D ∘L (A - B)) := by
      ext x; simp [A', B', D', smul_sub, smul_smul, mul_comm]
    rw [h1', h2',
      opTrace_smul (IsSchatten.comp_left zero_lt_one
        (IsSchatten.add le_rfl (hA.isSchatten zero_lt_one) (hB.isSchatten zero_lt_one)) C),
      opTrace_smul (IsSchatten.comp_left zero_lt_one
        (IsSchatten.sub le_rfl (hA.isSchatten zero_lt_one) (hB.isSchatten zero_lt_one)) D),
      mul_add]
  rw [hscale, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hNCD_pos.le, Real.norm_of_nonneg hNAB_pos.le] at hunit_bd
  have hprod_pos : 0 < N_CD * N_AB := mul_pos hNCD_pos hNAB_pos
  calc ‖opTrace (C ∘L (A + B)) + opTrace (D ∘L (A - B))‖
      = (N_CD * N_AB) * (N_CD⁻¹ * N_AB⁻¹ * ‖opTrace (C ∘L (A + B)) + opTrace (D ∘L (A - B))‖) := by
        field_simp [hNCD_pos.ne', hNAB_pos.ne']
    _ ≤ (N_CD * N_AB) * (2 : ℝ) ^ q⁻¹ := mul_le_mul_of_nonneg_left hunit_bd hprod_pos.le
    _ = (2 : ℝ) ^ q⁻¹ * N_CD * N_AB := by ring

end ComplexInterpolationClarkson

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact Hilbert–Schmidt parallelogram law on non-commuting `2×2` matrices. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 1]
    A * B ≠ B * A ∧
      matrixSchattenNorm 2 (A + B) ^ (2 : ℝ) + matrixSchattenNorm 2 (A - B) ^ (2 : ℝ) =
        2 * (matrixSchattenNorm 2 A ^ (2 : ℝ) + matrixSchattenNorm 2 B ^ (2 : ℝ)) := by
  intro A B
  refine ⟨?_, matrixSchattenNorm_two_parallelogram A B⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

end MatrixInequalities.LibF
