/-
Foundations of `LibF` (`matrix-inequalities`):
Singular-Kernel Douglas Factorization & Block Trace Cancellation Lemma .

Proves:
1. `hermitian_sandwich_douglas_factorization`: for PSD `S` and Hermitian `H` with `S ± H ≥ 0`,
   there exist Hermitian `R, T` with `R² = S`, `1 - Tᴴ T ≥ 0`, and `R T R = H`.
2. `block_trace_cancel_step2`: for orthogonal projections `P, P_-` (`P P_- = 0`) and Hermitian `M`,
   `Re tr((P - P_-) M^2) ≤ Re tr(P M^2) - Re tr(P_- (P_⊥ M P_⊥)^2)`.
-/
import MatrixInequalities.LibF.CourantFischerMirror

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section HermitianSandwichMajorization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Singular-Kernel Douglas Factorization :**
For any PSD `S` and Hermitian `H` with `S ± H ≥ 0`, there exist Hermitian `R, T` such that
`R * R = S`, `(1 - Tᴴ * T).PosSemidef`, and `R * T * R = H`. -/
theorem hermitian_sandwich_douglas_factorization {S H : Matrix n n ℂ}
    (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef) :
    ∃ (R T : Matrix n n ℂ), R.IsHermitian ∧ T.IsHermitian ∧
      R * R = S ∧ (1 - Tᴴ * T).PosSemidef ∧ R * T * R = H := by
  have hSh : S.IsHermitian := hS.isHermitian
  have hnn : ∀ i : n, 0 ≤ hSh.eigenvalues i := hSh.posSemidef_iff_eigenvalues_nonneg.mp hS
  set U : Matrix n n ℂ := (hSh.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hSh.eigenvectorUnitary.2
  have hU_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hSh.eigenvectorUnitary.2
  have hS_spec : S = U * Matrix.diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hSh.spectral_theorem
  let dR : n → ℂ := fun i => (Real.sqrt (hSh.eigenvalues i) : ℂ)
  let dPinv : n → ℂ := fun i => if hSh.eigenvalues i = 0 then 0 else ((Real.sqrt (hSh.eigenvalues i))⁻¹ : ℂ)
  let dP : n → ℂ := fun i => if hSh.eigenvalues i = 0 then 0 else 1
  let R : Matrix n n ℂ := U * Matrix.diagonal dR * star U
  let Rpinv : Matrix n n ℂ := U * Matrix.diagonal dPinv * star U
  let Pran : Matrix n n ℂ := U * Matrix.diagonal dP * star U
  have hHermDiag : ∀ (V : Matrix n n ℂ) (f : n → ℂ), (∀ i, star (f i) = f i) →
      (V * Matrix.diagonal f * star V).IsHermitian := fun V f hf => by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hsf : star f = f := funext fun i => by simpa only [Pi.star_apply] using hf i
    rw [hsf, Matrix.mul_assoc]
  have hRh : R.IsHermitian := hHermDiag U dR fun i => by simp [dR]
  have hRpinv_h : Rpinv.IsHermitian := hHermDiag U dPinv fun i => by
    dsimp only [dPinv]; split_ifs <;> simp
  have hPh : Pran.IsHermitian := hHermDiag U dP fun i => by
    dsimp only [dP]; split_ifs <;> simp
  have hRR : R * R = S := by
    dsimp only [R]
    calc U * Matrix.diagonal dR * star U * (U * Matrix.diagonal dR * star U)
        = U * (Matrix.diagonal dR * (star U * U) * Matrix.diagonal dR) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * star U := by
          rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hd : (fun i => dR i * dR i) = RCLike.ofReal ∘ hSh.eigenvalues := funext fun i => by
            dsimp only [dR, Function.comp_apply]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn i), RCLike.ofReal_eq_complex_ofReal]
          rw [hd]
      _ = S := hS_spec.symm
  have hRP : R * Rpinv = Pran := by
    dsimp only [R, Rpinv, Pran]
    calc U * Matrix.diagonal dR * star U * (U * Matrix.diagonal dPinv * star U)
        = U * (Matrix.diagonal dR * (star U * U) * Matrix.diagonal dPinv) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dP * star U := by
          rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hd : (fun i => dR i * dPinv i) = dP := funext fun i => by
            dsimp only [dR, dPinv, dP]
            by_cases h0 : hSh.eigenvalues i = 0
            · simp [h0]
            · simp only [h0, ↓reduceIte]
              have hpos : 0 < Real.sqrt (hSh.eigenvalues i) :=
                Real.sqrt_pos.mpr (lt_of_le_of_ne (hnn i) (Ne.symm h0))
              exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
          rw [hd]
  have hPR : Rpinv * R = Pran := by
    have := congrArg Matrix.conjTranspose hRP
    rw [Matrix.conjTranspose_mul, hRh.eq, hRpinv_h.eq, hPh.eq] at this
    exact this
  have hRpinv_S : Rpinv * S * Rpinv = Pran := by
    calc Rpinv * S * Rpinv = Rpinv * (R * R) * Rpinv := by rw [hRR]
      _ = (Rpinv * R) * (R * Rpinv) := by simp only [Matrix.mul_assoc]
      _ = Pran * Pran := by rw [hPR, hRP]
      _ = Pran := by
          dsimp only [Pran]
          calc U * Matrix.diagonal dP * star U * (U * Matrix.diagonal dP * star U)
              = U * (Matrix.diagonal dP * (star U * U) * Matrix.diagonal dP) * star U := by
                simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal dP * star U := by
                rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                have hd : (fun i => dP i * dP i) = dP := funext fun i => by
                  dsimp only [dP]; split_ifs <;> simp
                rw [hd]
  let T : Matrix n n ℂ := Rpinv * H * Rpinv
  have hTh : T.IsHermitian := by
    rw [Matrix.IsHermitian]
    calc (Rpinv * H * Rpinv)ᴴ = Rpinvᴴ * (Rpinv * H)ᴴ := Matrix.conjTranspose_mul (Rpinv * H) Rpinv
      _ = Rpinvᴴ * (Hᴴ * Rpinvᴴ) := by rw [Matrix.conjTranspose_mul Rpinv H]
      _ = Rpinv * (H * Rpinv) := by rw [hRpinv_h.eq, hH.eq]
      _ = Rpinv * H * Rpinv := (Matrix.mul_assoc Rpinv H Rpinv).symm
  have h1Pran : ((1 : Matrix n n ℂ) - Pran).PosSemidef := by
    have h1_eq : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * star U := by
      rw [Matrix.mul_one, hUU]
    have hsub : (1 : Matrix n n ℂ) - Pran =
        (star U)ᴴ * Matrix.diagonal (fun i => if hSh.eigenvalues i = 0 then (1 : ℂ) else 0) * star U := by
      conv_lhs => rw [h1_eq]
      dsimp only [Pran]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      congr 2; ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply, dP]; split_ifs <;> simp
    rw [hsub]
    have hD_psd : (Matrix.diagonal (fun i => if hSh.eigenvalues i = 0 then (1 : ℂ) else 0)).PosSemidef := by
      have hfac : Matrix.diagonal (fun i => if hSh.eigenvalues i = 0 then (1 : ℂ) else 0) =
          (Matrix.diagonal (fun i => if hSh.eigenvalues i = 0 then (1 : ℂ) else 0))ᴴ *
            Matrix.diagonal (fun i => if hSh.eigenvalues i = 0 then (1 : ℂ) else 0) := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    exact hD_psd.conjTranspose_mul_mul_same (star U)
  have hT_plus : ((1 : Matrix n n ℂ) + T).PosSemidef := by
    have h1 : (Pran + T).PosSemidef := by
      have heq : Pran + T = Rpinvᴴ * (S + H) * Rpinv := by
        rw [hRpinv_h.eq, Matrix.mul_add, Matrix.add_mul, hRpinv_S]
      rw [heq]; exact hplus.conjTranspose_mul_mul_same Rpinv
    have hsplit : (1 : Matrix n n ℂ) + T = ((1 : Matrix n n ℂ) - Pran) + (Pran + T) := by abel
    rw [hsplit]; exact h1Pran.add h1
  have hT_minus : ((1 : Matrix n n ℂ) - T).PosSemidef := by
    have h1 : (Pran - T).PosSemidef := by
      have heq : Pran - T = Rpinvᴴ * (S - H) * Rpinv := by
        rw [hRpinv_h.eq, Matrix.mul_sub, Matrix.sub_mul, hRpinv_S]
      rw [heq]; exact hminus.conjTranspose_mul_mul_same Rpinv
    have hsplit : (1 : Matrix n n ℂ) - T = ((1 : Matrix n n ℂ) - Pran) + (Pran - T) := by abel
    rw [hsplit]; exact h1Pran.add h1
  have hT_contr : (1 - Tᴴ * T).PosSemidef := by
    rw [hTh.eq]
    set UT : Matrix n n ℂ := (hTh.eigenvectorUnitary : Matrix n n ℂ)
    have hUT_mul : star UT * UT = 1 := Unitary.star_mul_self_of_mem hTh.eigenvectorUnitary.2
    have hUT_mul' : UT * star UT = 1 := Unitary.mul_star_self_of_mem hTh.eigenvectorUnitary.2
    have hT_spec : T = UT * Matrix.diagonal (RCLike.ofReal ∘ hTh.eigenvalues) * star UT := by
      simpa [UT, Unitary.conjStarAlgAut_apply] using hTh.spectral_theorem
    have h1T2 : (1 : Matrix n n ℂ) - T * T =
        (star UT)ᴴ * Matrix.diagonal (fun i => ((1 - hTh.eigenvalues i ^ 2 : ℝ) : ℂ)) * star UT := by
      have h1_eq : (1 : Matrix n n ℂ) = UT * (1 : Matrix n n ℂ) * star UT := by rw [Matrix.mul_one, hUT_mul']
      have hT2 : T * T = UT * Matrix.diagonal (fun i => ((hTh.eigenvalues i ^ 2 : ℝ) : ℂ)) * star UT := by
        conv_lhs => rw [hT_spec]
        calc UT * Matrix.diagonal (RCLike.ofReal ∘ hTh.eigenvalues) * star UT *
              (UT * Matrix.diagonal (RCLike.ofReal ∘ hTh.eigenvalues) * star UT)
            = UT * (Matrix.diagonal (RCLike.ofReal ∘ hTh.eigenvalues) * (star UT * UT) *
                Matrix.diagonal (RCLike.ofReal ∘ hTh.eigenvalues)) * star UT := by simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [hUT_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp [pow_two]
      rw [hT2]
      conv_lhs => rw [h1_eq]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      congr 2; ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [h1T2]
    have heig_bd : ∀ i : n, 0 ≤ 1 - hTh.eigenvalues i ^ 2 := fun i => by
      have h1 := (Complex.le_def.mp (hT_plus.dotProduct_mulVec_nonneg (hTh.eigenvectorBasis i).ofLp)).1
      have h2 := (Complex.le_def.mp (hT_minus.dotProduct_mulVec_nonneg (hTh.eigenvectorBasis i).ofLp)).1
      have hnorm : star (hTh.eigenvectorBasis i).ofLp ⬝ᵥ (hTh.eigenvectorBasis i).ofLp = 1 := by
        have h' : ⟪hTh.eigenvectorBasis i, hTh.eigenvectorBasis i⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hTh.eigenvectorBasis.orthonormal.1 i]; simp
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h'
        exact h'
      have hTv : T *ᵥ (hTh.eigenvectorBasis i).ofLp = (hTh.eigenvalues i : ℂ) • (hTh.eigenvectorBasis i).ofLp :=
        hTh.mulVec_eigenvectorBasis i
      have hp' : 0 ≤ 1 + hTh.eigenvalues i := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, hTv, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hnorm, mul_one, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h1
        exact h1
      have hm' : 0 ≤ 1 - hTh.eigenvalues i := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hTv, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, hnorm, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h2
        exact h2
      nlinarith
    have hD_psd : (Matrix.diagonal (fun i => ((1 - hTh.eigenvalues i ^ 2 : ℝ) : ℂ))).PosSemidef := by
      have hfac : Matrix.diagonal (fun i => ((1 - hTh.eigenvalues i ^ 2 : ℝ) : ℂ)) =
          (Matrix.diagonal (fun i => (Real.sqrt (1 - hTh.eigenvalues i ^ 2) : ℂ)))ᴴ *
            Matrix.diagonal (fun i => (Real.sqrt (1 - hTh.eigenvalues i ^ 2) : ℂ)) := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (heig_bd i)]
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    exact hD_psd.conjTranspose_mul_mul_same (star UT)
  have hker : ∀ x : n → ℂ, S *ᵥ x = 0 → H *ᵥ x = 0 := by
    intro x hSx
    have hq1 := (Complex.le_def.mp (hplus.dotProduct_mulVec_nonneg x)).1
    have hq2 := (Complex.le_def.mp (hminus.dotProduct_mulVec_nonneg x)).1
    rw [Matrix.add_mulVec, hSx, zero_add, Complex.zero_re] at hq1
    rw [Matrix.sub_mulVec, hSx, zero_sub, dotProduct_neg, Complex.neg_re, Complex.zero_re] at hq2
    have hre0 : (star x ⬝ᵥ (H *ᵥ x)).re = 0 := by linarith
    have hSH_psd : (S + H).PosSemidef := hplus
    have hSH_h : (S + H).IsHermitian := hSH_psd.isHermitian
    have hSH_nn : ∀ i : n, 0 ≤ hSH_h.eigenvalues i :=
      hSH_h.posSemidef_iff_eigenvalues_nonneg.mp hSH_psd
    set B : Matrix n n ℂ := (hSH_h.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (Real.sqrt (hSH_h.eigenvalues i) : ℂ)) *
      star (hSH_h.eigenvectorUnitary : Matrix n n ℂ)
    have hBh : B.IsHermitian := hHermDiag _ _ fun i => by simp
    have hBB : Bᴴ * B = S + H := by
      rw [hBh.eq]; dsimp only [B]
      calc (hSH_h.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (Real.sqrt (hSH_h.eigenvalues i) : ℂ)) *
            star (hSH_h.eigenvectorUnitary : Matrix n n ℂ) *
            ((hSH_h.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (Real.sqrt (hSH_h.eigenvalues i) : ℂ)) *
            star (hSH_h.eigenvectorUnitary : Matrix n n ℂ))
          = (hSH_h.eigenvectorUnitary : Matrix n n ℂ) *
            (Matrix.diagonal (fun i => (Real.sqrt (hSH_h.eigenvalues i) : ℂ)) *
              (star (hSH_h.eigenvectorUnitary : Matrix n n ℂ) *
                (hSH_h.eigenvectorUnitary : Matrix n n ℂ)) *
              Matrix.diagonal (fun i => (Real.sqrt (hSH_h.eigenvalues i) : ℂ))) *
            star (hSH_h.eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
        _ = (hSH_h.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hSH_h.eigenvalues) *
            star (hSH_h.eigenvectorUnitary : Matrix n n ℂ) := by
              rw [Unitary.star_mul_self_of_mem hSH_h.eigenvectorUnitary.2, Matrix.mul_one,
                Matrix.diagonal_mul_diagonal]
              have hd : (fun i => (Real.sqrt (hSH_h.eigenvalues i) : ℂ) *
                  (Real.sqrt (hSH_h.eigenvalues i) : ℂ)) = RCLike.ofReal ∘ hSH_h.eigenvalues :=
                funext fun i => by
                  dsimp only [Function.comp_apply]
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hSH_nn i),
                    RCLike.ofReal_eq_complex_ofReal]
              rw [hd]
        _ = S + H := by simpa [Unitary.conjStarAlgAut_apply] using hSH_h.spectral_theorem.symm
    have hBx_norm : (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re = 0 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hBB,
        Matrix.add_mulVec, hSx, zero_add, hre0]
    have hBx0 : B *ᵥ x = 0 := by
      ext i
      have hsum : ∑ j : n, ‖(B *ᵥ x) j‖ ^ 2 = 0 := by
        have h1 : (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re = ∑ j : n, ‖(B *ᵥ x) j‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      have hi : ‖(B *ᵥ x) i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hSHx0 : (S + H) *ᵥ x = 0 := by
      rw [← hBB, ← Matrix.mulVec_mulVec, hBx0, Matrix.mulVec_zero]
    rw [Matrix.add_mulVec, hSx, zero_add] at hSHx0
    exact hSHx0
  have hHP : H * (1 - Pran) = 0 := by
    ext i j
    have hcol : (S * (1 - Pran)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      have hSP : S * Pran = S := by
        conv_lhs => rw [hS_spec]
        dsimp only [Pran]
        calc U * Matrix.diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * star U *
              (U * Matrix.diagonal dP * star U)
            = U * (Matrix.diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * (star U * U) *
                Matrix.diagonal dP) * star U := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * star U := by
              rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              have hd : (fun i => (RCLike.ofReal ∘ hSh.eigenvalues) i * dP i) =
                  RCLike.ofReal ∘ hSh.eigenvalues := funext fun a => by
                dsimp only [Function.comp_apply, dP]
                by_cases h0 : hSh.eigenvalues a = 0 <;> simp [h0]
              rw [hd]
          _ = S := hS_spec.symm
      rw [hSP, sub_self]
    have hSx : S *ᵥ ((1 - Pran).col j) = 0 := by
      ext a
      have h1 := congrFun (congrFun hcol a) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using h1
    have hHx := hker _ hSx
    have h2 := congrFun hHx i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using h2
  have hHPran : H * Pran = H := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hHP; exact hHP.symm
  have hPranH : Pran * H = H := by
    have := congrArg Matrix.conjTranspose hHPran
    rwa [Matrix.conjTranspose_mul, hPh.eq, hH.eq] at this
  have hRTR : R * T * R = H := by
    dsimp only [T]
    calc R * (Rpinv * H * Rpinv) * R = (R * Rpinv) * H * (Rpinv * R) := by simp only [Matrix.mul_assoc]
      _ = Pran * H * Pran := by rw [hRP, hPR]
      _ = H := by rw [hPranH, hHPran]
  exact ⟨R, T, hRh, hTh, hRR, hT_contr, hRTR⟩

/-- Exact off-diagonal block cancellation identity for Step 2 of Theorem 2 :
for Hermitian `M` and orthogonal projections `P, P_m` with `P_perp = 1 - P`, `P_m * P = 0`,
`P_m ≤ P_perp`, `Q = P_perp - P_m`:
`Re tr(P M²) - Re tr(P_m M²) = ‖P M P‖_F² + ‖P M Q‖_F² - Re tr(P_m (P_perp M P_perp)²)`. -/
theorem block_trace_cancel_step2 {M P Pm : Matrix n n ℂ}
    (hM : M.IsHermitian) (hPh : P.IsHermitian) (hPid : P * P = P)
    (hPmh : Pm.IsHermitian) (hPmid : Pm * Pm = Pm) (hPPm : P * Pm = 0) :
    let Pperp := 1 - P
    let Q := Pperp - Pm
    ((P * (M * M)).trace).re - ((Pm * (M * M)).trace).re =
      frobSq (P * M * P) + frobSq (P * M * Q) -
        ((Pm * ((Pperp * M * Pperp) * (Pperp * M * Pperp))).trace).re := by
  intro Pperp Q
  have hPmP : Pm * P = 0 := by
    have := congrArg Matrix.conjTranspose hPPm
    rwa [Matrix.conjTranspose_mul, hPh.eq, hPmh.eq, Matrix.conjTranspose_zero] at this
  have hPperph : Pperp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
  have hPperpid : Pperp * Pperp = Pperp := by
    show (1 - P) * (1 - P) = 1 - P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPid]; abel
  have hQh : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hPperph.eq, hPmh.eq]
  have hPmPperp : Pm * Pperp = Pm := by
    show Pm * (1 - P) = Pm; rw [Matrix.mul_sub, Matrix.mul_one, hPmP, sub_zero]
  have hPperpPm : Pperp * Pm = Pm := by
    show (1 - P) * Pm = Pm; rw [Matrix.sub_mul, Matrix.one_mul, hPPm, sub_zero]
  have hQid : Q * Q = Q := by
    calc Q * Q = Pperp * Pperp - Pperp * Pm - Pm * Pperp + Pm * Pm := by
          dsimp only [Q]; noncomm_ring
      _ = Pperp - Pm - Pm + Pm := by rw [hPperpid, hPperpPm, hPmPperp, hPmid]
      _ = Q := by dsimp only [Q]; abel
  have hPmQ : Pm * Q = 0 := by
    show Pm * (Pperp - Pm) = 0; rw [Matrix.mul_sub, hPmPperp, hPmid, sub_self]
  have hQPm : Q * Pm = 0 := by
    show (Pperp - Pm) * Pm = 0; rw [Matrix.sub_mul, hPperpPm, hPmid, sub_self]
  have hsum1 : P + Pm + Q = 1 := by dsimp only [Q, Pperp]; abel
  have htr_P : ((P * (M * M)).trace).re =
      frobSq (P * M * P) + frobSq (P * M * Pm) + frobSq (P * M * Q) := by
    have hsplit : P * (M * M) = P * M * P * M + P * M * Pm * M + P * M * Q * M := by
      calc P * (M * M) = P * M * (P + Pm + Q) * M := by rw [hsum1, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have h1 : (P * M * P * M).trace = ((P * M * P)ᴴ * (P * M * P)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh.eq, hM.eq]
      calc (P * M * P * M).trace = ((P * P) * M * (P * P) * M).trace := by rw [hPid]
        _ = (P * (P * M * P * P * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (P * M * P * P * M * P).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have h2 : (P * M * Pm * M).trace = ((P * M * Pm)ᴴ * (P * M * Pm)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh.eq, hPmh.eq, hM.eq]
      calc (P * M * Pm * M).trace = ((P * P) * M * (Pm * Pm) * M).trace := by rw [hPid, hPmid]
        _ = (P * (P * M * Pm * Pm * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (P * M * Pm * Pm * M * P).trace := Matrix.trace_mul_comm _ _
        _ = ((P * M * Pm) * (Pm * M * P)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Pm * M * P) * (P * M * Pm)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have h3 : (P * M * Q * M).trace = ((P * M * Q)ᴴ * (P * M * Q)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh.eq, hQh.eq, hM.eq]
      calc (P * M * Q * M).trace = ((P * P) * M * (Q * Q) * M).trace := by rw [hPid, hQid]
        _ = (P * (P * M * Q * Q * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (P * M * Q * Q * M * P).trace := Matrix.trace_mul_comm _ _
        _ = ((P * M * Q) * (Q * M * P)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Q * M * P) * (P * M * Q)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hsplit, Matrix.trace_add, Matrix.trace_add, h1, h2, h3, Complex.add_re, Complex.add_re]
    rfl
  have htr_Pm : ((Pm * (M * M)).trace).re =
      frobSq (P * M * Pm) + ((Pm * ((Pperp * M * Pperp) * (Pperp * M * Pperp))).trace).re := by
    have hsplit : Pm * (M * M) = Pm * M * P * M + Pm * M * Pperp * M := by
      have h1 : P + Pperp = 1 := by dsimp only [Pperp]; abel
      calc Pm * (M * M) = Pm * M * (P + Pperp) * M := by rw [h1, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have h1 : (Pm * M * P * M).trace = ((P * M * Pm)ᴴ * (P * M * Pm)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh.eq, hPmh.eq, hM.eq]
      calc (Pm * M * P * M).trace = ((Pm * Pm) * M * (P * P) * M).trace := by rw [hPmid, hPid]
        _ = (Pm * (Pm * M * P * P * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (Pm * M * P * P * M * Pm).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have h2 : (Pm * M * Pperp * M).trace =
        (Pm * ((Pperp * M * Pperp) * (Pperp * M * Pperp))).trace := by
      calc (Pm * M * Pperp * M).trace
          = ((Pm * Pm) * M * Pperp * M).trace := by rw [hPmid]
        _ = (Pm * (Pm * M * Pperp * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (Pm * M * Pperp * M * Pm).trace := Matrix.trace_mul_comm _ _
        _ = ((Pm * Pperp) * M * (Pperp * Pperp) * M * (Pperp * Pm)).trace := by
            rw [hPmPperp, hPperpid, hPperpPm]
        _ = ((Pm * (Pperp * M * Pperp * Pperp * M * Pperp)) * Pm).trace := by simp only [Matrix.mul_assoc]
        _ = (Pm * (Pm * (Pperp * M * Pperp * Pperp * M * Pperp))).trace := Matrix.trace_mul_comm _ _
        _ = _ := by rw [← Matrix.mul_assoc, hPmid]; simp only [Matrix.mul_assoc]
    rw [hsplit, Matrix.trace_add, h1, h2, Complex.add_re]
    rfl
  linarith

end HermitianSandwichMajorization

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: singular-kernel Douglas factorization on a rank-1 singular `2×2` PSD
matrix `S = diag(4, 0)` and `H = diag(2, 0)`. -/
example :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![4, 0; 0, 0]
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 0]
    ∃ R T : Matrix (Fin 2) (Fin 2) ℂ,
      R.IsHermitian ∧ T.IsHermitian ∧ R * R = S ∧ (1 - Tᴴ * T).PosSemidef ∧ R * T * R = H := by
  intro S H
  have hS : S.PosSemidef := by
    have hfac : S = !![(2 : ℂ), 0; 0, 0]ᴴ * !![(2 : ℂ), 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  have hplus : (S + H).PosSemidef := by
    have hfac : S + H = !![(Real.sqrt 6 : ℂ), 0; 0, 0]ᴴ * !![(Real.sqrt 6 : ℂ), 0; 0, 0] := by
      have hsq : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [S, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsq]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hminus : (S - H).PosSemidef := by
    have hfac : S - H = !![(Real.sqrt 2 : ℂ), 0; 0, 0]ᴴ * !![(Real.sqrt 2 : ℂ), 0; 0, 0] := by
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [S, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsq]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact hermitian_sandwich_douglas_factorization hS hH hplus hminus

end MatrixInequalities.LibF
