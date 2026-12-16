import MatrixInequalities.SchattenParallelogram

/-!
# Raw `PosSemidef` Sharp `8/9` & `13/16` Multinomials & Thm. 2 Counterexamples

Closes Theorem 2, Theorem 2 boundary counterexamples (`p = 1, 3, 4` & `d = 3` unitary),
and all-m planar m-gon (`13/16` 4-matrix multinomial) directly on raw `Matrix.PosSemidef`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open MatrixInequalities.LibF MatrixInequalities.LibOp

universe u

namespace MatrixInequalities

/-! ## Part 2: Raw `PosSemidef` Sharp `8/9` Trinomial & `13/16` 4-Matrix Multinomial -/

section RawPosSemidefMultinomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Spectral Range-Projected Douglas Factorization for 3 PSD Matrices:**
Given raw PSD `A, B, C : Matrix n n ℂ` with `S = A + B + C`, constructs Hermitian `R` (`R² = S`)
and `EA, EB, EC` with `EAᴴ EA + EBᴴ EB + ECᴴ EC ≤ 1` and `R (E_•ᴴ E_•) R = •`. -/
theorem psd_sum_douglas_factorization {n : Type u} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    ∃ (R EA EB EC : Matrix n n ℂ),
      R.IsHermitian ∧
      R * R = A + B + C ∧
      (1 - (EAᴴ * EA + EBᴴ * EB + ECᴴ * EC)).PosSemidef ∧
      R * (EAᴴ * EA) * R = A ∧
      R * (EBᴴ * EB) * R = B ∧
      R * (ECᴴ * EC) * R = C := by
  let S : Matrix n n ℂ := A + B + C
  have hS : S.PosSemidef := (hA.add hB).add hC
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
  have hHermDiag : ∀ (f : n → ℂ), (∀ i, star (f i) = f i) →
      (U * Matrix.diagonal f * star U).IsHermitian := fun f hf => by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hsf : star f = f := funext fun i => by simpa only [Pi.star_apply] using hf i
    rw [hsf, Matrix.mul_assoc]
  have hRh : R.IsHermitian := hHermDiag dR fun i => by simp [dR]
  have hRpinv_h : Rpinv.IsHermitian := hHermDiag dPinv fun i => by dsimp only [dPinv]; split_ifs <;> simp
  have hPh : Pran.IsHermitian := hHermDiag dP fun i => by dsimp only [dP]; split_ifs <;> simp
  have hRR : R * R = S := by
    dsimp only [R]
    calc U * Matrix.diagonal dR * star U * (U * Matrix.diagonal dR * star U)
        = U * (Matrix.diagonal dR * (star U * U) * Matrix.diagonal dR) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * star U := by
          rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hdiag : (fun i => dR i * dR i) = (RCLike.ofReal ∘ hSh.eigenvalues) := by
            funext i; dsimp only [dR, Function.comp_apply]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn i), RCLike.ofReal_eq_complex_ofReal]
          rw [hdiag]
      _ = S := hS_spec.symm
  have hRP : R * Rpinv = Pran := by
    dsimp only [R, Rpinv, Pran]
    calc U * Matrix.diagonal dR * star U * (U * Matrix.diagonal dPinv * star U)
        = U * (Matrix.diagonal dR * (star U * U) * Matrix.diagonal dPinv) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dP * star U := by
          rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hdiag : (fun i => dR i * dPinv i) = dP := by
            funext i; dsimp only [dR, dPinv, dP]
            by_cases h0 : hSh.eigenvalues i = 0
            · simp [h0]
            · simp only [h0, ↓reduceIte]
              have hpos : 0 < Real.sqrt (hSh.eigenvalues i) :=
                Real.sqrt_pos.mpr (lt_of_le_of_ne (hnn i) (Ne.symm h0))
              exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
          rw [hdiag]
  have hPR : Rpinv * R = Pran := by
    have := congrArg Matrix.conjTranspose hRP
    rwa [Matrix.conjTranspose_mul, hRh.eq, hRpinv_h.eq, hPh.eq] at this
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
                have hdiag : (fun i => dP i * dP i) = dP := by
                  funext i; dsimp only [dP]; split_ifs <;> simp
                rw [hdiag]
  have h1Pran : ((1 : Matrix n n ℂ) - Pran).PosSemidef := by
    have h1_eq : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * star U := by rw [Matrix.mul_one, hUU]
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
  -- Helper: if `0 ≤ X ≤ S`, then `Pran * X * Pran = X`.
  have hPran_fix : ∀ {X : Matrix n n ℂ} (hX : X.PosSemidef) (hSX : (S - X).PosSemidef),
      Pran * X * Pran = X := by
    intro X hX hSX
    have hker : ∀ x : n → ℂ, S *ᵥ x = 0 → X *ᵥ x = 0 := by
      intro x hSx
      have hq1 : 0 ≤ (star x ⬝ᵥ (X *ᵥ x)).re := posSemidef_quad_re_nonneg hX x
      have hq2 : 0 ≤ (star x ⬝ᵥ ((S - X) *ᵥ x)).re := posSemidef_quad_re_nonneg hSX x
      rw [Matrix.sub_mulVec, hSx, zero_sub, dotProduct_neg, Complex.neg_re] at hq2
      have hre0 : (star x ⬝ᵥ (X *ᵥ x)).re = 0 := by linarith
      let RX := psdSqrt hX
      have hRXh : RXᴴ = RX := (psdSqrt_isHermitian hX).eq
      have hRX2 : RXᴴ * RX = X := by rw [hRXh, psdSqrt_mul_self hX]
      have hnorm0 : (star (RX *ᵥ x) ⬝ᵥ (RX *ᵥ x)).re = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hRX2, hre0]
      have hRXx0 : RX *ᵥ x = 0 := by
        ext i
        have hsum : ∑ j : n, ‖(RX *ᵥ x) j‖ ^ 2 = 0 := by
          have h1 : (star (RX *ᵥ x) ⬝ᵥ (RX *ᵥ x)).re = ∑ j : n, ‖(RX *ᵥ x) j‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          linarith
        have hi : ‖(RX *ᵥ x) i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      rw [← hRX2, ← Matrix.mulVec_mulVec, hRXx0, Matrix.mulVec_zero]
    have hX1P : X * (1 - Pran) = 0 := by
      ext i j
      have hcol : S * (1 - Pran) = 0 := by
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
                have hdiag : (fun a => (RCLike.ofReal ∘ hSh.eigenvalues) a * dP a) =
                    (RCLike.ofReal ∘ hSh.eigenvalues) := by
                  funext a; dsimp only [Function.comp_apply, dP]
                  by_cases h0 : hSh.eigenvalues a = 0 <;> simp [h0]
                rw [hdiag]
            _ = S := hS_spec.symm
        rw [hSP, sub_self]
      have hSx : S *ᵥ ((1 - Pran).col j) = 0 := by
        ext a; have h1 := congrFun (congrFun hcol a) j
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using h1
      have hXx := hker _ hSx
      have h2 := congrFun hXx i
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using h2
    have hXP : X * Pran = X := by rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hX1P; exact hX1P.symm
    have hPX : Pran * X = X := by
      have := congrArg Matrix.conjTranspose hXP
      rwa [Matrix.conjTranspose_mul, hPh.eq, hX.isHermitian.eq] at this
    rw [hPX, hXP]
  let MA : Matrix n n ℂ := Rpinv * A * Rpinv
  let MB : Matrix n n ℂ := Rpinv * B * Rpinv
  let MC : Matrix n n ℂ := Rpinv * C * Rpinv
  have hMA : MA.PosSemidef := by
    have : MA = Rpinvᴴ * A * Rpinv := by rw [hRpinv_h.eq]
    rw [this]; exact hA.conjTranspose_mul_mul_same Rpinv
  have hMB : MB.PosSemidef := by
    have : MB = Rpinvᴴ * B * Rpinv := by rw [hRpinv_h.eq]
    rw [this]; exact hB.conjTranspose_mul_mul_same Rpinv
  have hMC : MC.PosSemidef := by
    have : MC = Rpinvᴴ * C * Rpinv := by rw [hRpinv_h.eq]
    rw [this]; exact hC.conjTranspose_mul_mul_same Rpinv
  let EA := psdSqrt hMA
  let EB := psdSqrt hMB
  let EC := psdSqrt hMC
  have hEA : EAᴴ * EA = MA := by rw [(psdSqrt_isHermitian hMA).eq, psdSqrt_mul_self hMA]
  have hEB : EBᴴ * EB = MB := by rw [(psdSqrt_isHermitian hMB).eq, psdSqrt_mul_self hMB]
  have hEC : ECᴴ * EC = MC := by rw [(psdSqrt_isHermitian hMC).eq, psdSqrt_mul_self hMC]
  refine ⟨R, EA, EB, EC, hRh, hRR, ?_, ?_, ?_, ?_⟩
  · rw [hEA, hEB, hEC]
    have hsum : MA + MB + MC = Pran := by
      dsimp only [MA, MB, MC]
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add]
      exact hRpinv_S
    rw [hsum]; exact h1Pran
  · rw [hEA]; dsimp only [MA]
    calc R * (Rpinv * A * Rpinv) * R = (R * Rpinv) * A * (Rpinv * R) := by simp only [Matrix.mul_assoc]
      _ = Pran * A * Pran := by rw [hRP, hPR]
      _ = A := hPran_fix hA (by show (A + B + C - A).PosSemidef; convert hB.add hC using 1; abel)
  · rw [hEB]; dsimp only [MB]
    calc R * (Rpinv * B * Rpinv) * R = (R * Rpinv) * B * (Rpinv * R) := by simp only [Matrix.mul_assoc]
      _ = Pran * B * Pran := by rw [hRP, hPR]
      _ = B := hPran_fix hB (by show (A + B + C - B).PosSemidef; convert hA.add hC using 1; abel)
  · rw [hEC]; dsimp only [MC]
    calc R * (Rpinv * C * Rpinv) * R = (R * Rpinv) * C * (Rpinv * R) := by simp only [Matrix.mul_assoc]
      _ = Pran * C * Pran := by rw [hRP, hPR]
      _ = C := hPran_fix hC (by show (A + B + C - C).PosSemidef; convert hA.add hB using 1; abel)

/-- **Theorem 2 :**
For EVERY finite `n` and EVERY three PSD matrices `A, B, C : Matrix n n ℂ`:
`(8 / 9) Re tr((A + B + C)⁴) ≤ ∑_{a+b+c=4} C(4; a, b, c) Re tr(Aᵃ Bᵇ Cᶜ)`. -/
theorem noncommutative_trinomial_eight_ninths_psd {n : Type u} [Fintype n] [DecidableEq n]
    {A B C : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
      trinomialQuarticSum A B C := by
  obtain ⟨R, EA, EB, EC, hR, hRR, hsum, hEqA, hEqB, hEqC⟩ :=
    psd_sum_douglas_factorization hA hB hC
  have hABC : R * (EAᴴ * EA) * R + R * (EBᴴ * EB) * R + R * (ECᴴ * EC) * R = R * R := by
    rw [hEqA, hEqB, hEqC, hRR]
  have h := noncommutative_trinomial_eight_ninths hR EA EB EC hsum hABC
  dsimp only at h
  rwa [hEqA, hEqB, hEqC] at h

/-- **Sharpness of `8/9` Trinomial with Explicit `PosSemidef` Certification (Mercedes-Benz POVM):** -/
theorem mercedes_benz_povm_sharpness_psd :
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, 1; 1, 1]
    let A1 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, star omega3; omega3, 1]
    let A2 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, omega3; star omega3, 1]
    A0.PosSemidef ∧ A1.PosSemidef ∧ A2.PosSemidef ∧
      A0 + A1 + A2 = 1 ∧
      (((A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2)).trace).re = 2 ∧
      trinomialQuarticSum A0 A1 A2 = 16 / 9 := by
  intro A0 A1 A2
  have hmb := mercedes_benz_povm_sharpness
  dsimp only at hmb
  have hscale : ∀ (u : ℂ), star u * u = 1 →
      ((1 / 3 : ℂ) • !![(1 : ℂ), u; star u, 1]).PosSemidef := by
    intro u hu
    have hsm : ((1 / 3 : ℂ) • !![(1 : ℂ), u; star u, 1]) =
        ((1 / 3 : ℝ) • (!![(1 : ℂ), u; 0, 0]ᴴ * !![(1 : ℂ), u; 0, 0])) := by
      rw [Complex.star_def] at hu
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.real_smul, hu]
    rw [hsm]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hA0 : A0.PosSemidef := hscale 1 (by simp)
  have hA1 : A1.PosSemidef := by
    have h := hscale (star omega3) (by rw [star_star]; exact omega3_mul_conj)
    simpa only [star_star] using h
  have hA2 : A2.PosSemidef := hscale omega3 conj_omega3_mul
  exact ⟨hA0, hA1, hA2, hmb.1, hmb.2.1, hmb.2.2⟩

/-- **Theorem 1(i) (Sharp `8/9` Noncommutative Trinomial Bound & Mercedes-Benz Attainment):**
For every finite `n` and every triple of PSD matrices `A, B, C : Matrix n n ℂ`,
`(8 / 9) Re tr((A + B + C)⁴) ≤ trinomialQuarticSum A B C`, with exact attainment at `n = 2`
by the regular Mercedes-Benz qubit POVM (`A0 + A1 + A2 = I₂`, `Re tr(S⁴) = 2`, `M₃ = 16/9`). -/
theorem noncommutative_trinomial_eight_ninths_sharp_psd :
    (∀ {n : Type u} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℂ},
      A.PosSemidef → B.PosSemidef → C.PosSemidef →
      (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
        trinomialQuarticSum A B C) ∧
    (let A0 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, 1; 1, 1]
     let A1 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, star omega3; omega3, 1]
     let A2 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, omega3; star omega3, 1]
     A0.PosSemidef ∧ A1.PosSemidef ∧ A2.PosSemidef ∧
       A0 + A1 + A2 = 1 ∧
       (((A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2)).trace).re = 2 ∧
       trinomialQuarticSum A0 A1 A2 = 16 / 9) :=
  ⟨fun hA hB hC => noncommutative_trinomial_eight_ninths_psd hA hB hC,
   mercedes_benz_povm_sharpness_psd⟩

omit [DecidableEq n] in
/-- Exact definitional unification between `m4Multinomial` and `multinomial4QuarticSum`. -/
lemma m4Multinomial_eq_multinomial4QuarticSum (A B C D : Matrix n n ℂ) :
    m4Multinomial A B C D = multinomial4QuarticSum A B C D := by
  unfold m4Multinomial multinomial4QuarticSum m4Tr4
  ring

/-- **Sharp Ordered Quartic 4-Term Matrix Multinomial Bound (`13/16`):**
For EVERY finite `n` and EVERY four PSD matrices `A0, A1, A2, A3 : Matrix n n ℂ`:
`(13 / 16) Re tr((A0 + A1 + A2 + A3)⁴) ≤ multinomial4QuarticSum A0 A1 A2 A3`. -/
theorem multinomial4_13_16_bound_psd {n : Type u} [Fintype n] [DecidableEq n]
    {A0 A1 A2 A3 : Matrix n n ℂ}
    (hA0 : A0.PosSemidef) (hA1 : A1.PosSemidef) (hA2 : A2.PosSemidef) (hA3 : A3.PosSemidef) :
    let S := A0 + A1 + A2 + A3
    (13 / 16 : ℝ) * ((S * S * S * S).trace).re ≤ multinomial4QuarticSum A0 A1 A2 A3 := by
  intro S
  let R0 := psdSqrt hA0
  let R1 := psdSqrt hA1
  let R2 := psdSqrt hA2
  let R3 := psdSqrt hA3
  have h0 : R0 * R0ᴴ = A0 := by rw [(psdSqrt_isHermitian hA0).eq, psdSqrt_mul_self hA0]
  have h1 : R1 * R1ᴴ = A1 := by rw [(psdSqrt_isHermitian hA1).eq, psdSqrt_mul_self hA1]
  have h2 : R2 * R2ᴴ = A2 := by rw [(psdSqrt_isHermitian hA2).eq, psdSqrt_mul_self hA2]
  have h3 : R3 * R3ᴴ = A3 := by rw [(psdSqrt_isHermitian hA3).eq, psdSqrt_mul_self hA3]
  have hb := multinomial4_13_16_bound R0 R1 R2 R3
  dsimp only at hb
  rw [h0, h1, h2, h3, m4Multinomial_eq_multinomial4QuarticSum] at hb
  exact hb

/-- **Sharpness of `13/16` 4-Matrix Multinomial with Explicit `PosSemidef` Certification:** -/
theorem multinomial4_planar_4gon_sharpness_psd :
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let A1 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
    let A2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let A3 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
    let S := A0 + A1 + A2 + A3
    A0.PosSemidef ∧ A1.PosSemidef ∧ A2.PosSemidef ∧ A3.PosSemidef ∧
      S = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((S * S * S * S).trace).re = 32 ∧
      multinomial4QuarticSum A0 A1 A2 A3 = 26 ∧
      multinomial4QuarticSum A0 A1 A2 A3 = (13 / 16 : ℝ) * ((S * S * S * S).trace).re := by
  intro A0 A1 A2 A3 S
  have hsh := multinomial4_planar_4gon_sharpness
  dsimp only at hsh
  have hA0 : A0 * A0ᴴ = A0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hA1 : A1 * A1ᴴ = A1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hA2 : A2 * A2ᴴ = A2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hA3 : A3 * A3ᴴ = A3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hS2 : S = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, A0, A1, A2, A3] <;> norm_num
  rw [hA0, hA1, hA2, hA3, m4Multinomial_eq_multinomial4QuarticSum] at hsh
  refine ⟨?_, ?_, ?_, ?_, hS2, hsh.1, hsh.2.1, hsh.2.2⟩
  · rw [← hA0]; simpa using Matrix.posSemidef_conjTranspose_mul_self A0ᴴ
  · rw [← hA1]; simpa using Matrix.posSemidef_conjTranspose_mul_self A1ᴴ
  · rw [← hA2]; simpa using Matrix.posSemidef_conjTranspose_mul_self A2ᴴ
  · rw [← hA3]; simpa using Matrix.posSemidef_conjTranspose_mul_self A3ᴴ

/-- **Theorem 1(ii) (Sharp `13/16` Four-Matrix Multinomial Bound & Planar 4-gon Attainment):**
For every finite `n` and every quadruple of PSD matrices `A0, A1, A2, A3 : Matrix n n ℂ`,
`(13 / 16) Re tr((A0 + A1 + A2 + A3)⁴) ≤ multinomial4QuarticSum A0 A1 A2 A3` (via the explicit
11-orbit integer NC-SOS identity), with exact attainment at `n = 2` by the planar 4-gon POVM
(`S = 2 I₂`, `Re tr(S⁴) = 32`, `M₄ = 26 = (13/16) * 32`). -/
theorem multinomial4_13_16_sharp_psd :
    (∀ {n : Type u} [Fintype n] [DecidableEq n] {A0 A1 A2 A3 : Matrix n n ℂ},
      A0.PosSemidef → A1.PosSemidef → A2.PosSemidef → A3.PosSemidef →
      let S := A0 + A1 + A2 + A3
      (13 / 16 : ℝ) * ((S * S * S * S).trace).re ≤ multinomial4QuarticSum A0 A1 A2 A3) ∧
    (let A0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
     let A1 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
     let A2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
     let A3 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
     let S := A0 + A1 + A2 + A3
     A0.PosSemidef ∧ A1.PosSemidef ∧ A2.PosSemidef ∧ A3.PosSemidef ∧
       S = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
       ((S * S * S * S).trace).re = 32 ∧
       multinomial4QuarticSum A0 A1 A2 A3 = 26 ∧
       multinomial4QuarticSum A0 A1 A2 A3 = (13 / 16 : ℝ) * ((S * S * S * S).trace).re) :=
  ⟨fun hA0 hA1 hA2 hA3 => multinomial4_13_16_bound_psd hA0 hA1 hA2 hA3,
   multinomial4_planar_4gon_sharpness_psd⟩

end RawPosSemidefMultinomial

/-! ## Part 3: Lean-Certified Theorem 2(iii) Boundary Counterexamples -/

section Theorem2BoundaryWitnesses

/-- Helper: for any `2 × 2` Hermitian matrix `X`, `‖X‖_{S_1}^2 ≥ (X 0 0 - X 1 1).re^2 + 4 ‖X 0 1‖^2`. -/
private lemma schatten1_sq_ge_diff_diag_offdiag {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    ((X 0 0 - X 1 1).re) ^ 2 + 4 * ‖X 0 1‖ ^ 2 ≤ matrixSchattenNorm 1 X ^ 2 := by
  have hs1 : matrixSchattenNorm 1 X = |hX.eigenvalues 0| + |hX.eigenvalues 1| := by
    have h1 := matrixSchattenNorm_rpow_hermitian hX (p := 1) (by norm_num)
    simp only [Real.rpow_one, Fin.sum_univ_two] at h1
    exact h1
  have htr : hX.eigenvalues 0 + hX.eigenvalues 1 = (X 0 0 + X 1 1).re := by
    have h1 := hX.trace_eq_sum_eigenvalues
    rw [Fin.sum_univ_two] at h1
    have hre := congrArg Complex.re h1
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hre.symm
  have htr2 : hX.eigenvalues 0 ^ 2 + hX.eigenvalues 1 ^ 2 = ((X * X).trace).re := by
    have h2 := matrixSchattenNorm_rpow_hermitian hX (p := 2) (by norm_num)
    have ht := matrixSchattenNorm_rpow_two_mul_nat X (le_refl 1)
    simp only [Nat.cast_one, mul_one, pow_one, hX.eq] at ht
    have h2' : matrixSchattenNorm 2 X ^ (2 : ℝ) = hX.eigenvalues 0 ^ 2 + hX.eigenvalues 1 ^ 2 := by
      rw [h2, Fin.sum_univ_two]; norm_cast; simp [sq_abs]
    linarith
  have hX10 : X 1 0 = star (X 0 1) := by
    have := congrFun (congrFun hX.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h00_im : (X 0 0).im = 0 := by
    have := congrFun (congrFun hX.eq 0) 0
    exact Complex.conj_eq_iff_im.mp (by simpa [Matrix.conjTranspose_apply] using this)
  have h11_im : (X 1 1).im = 0 := by
    have := congrFun (congrFun hX.eq 1) 1
    exact Complex.conj_eq_iff_im.mp (by simpa [Matrix.conjTranspose_apply] using this)
  have htr2_exp : ((X * X).trace).re = (X 0 0).re ^ 2 + (X 1 1).re ^ 2 + 2 * ‖X 0 1‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hX10,
      Complex.add_re, Complex.mul_re, h00_im, h11_im]
    have hnorm : (X 0 1 * star (X 0 1)).re = ‖X 0 1‖ ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hnorm' : (star (X 0 1) * X 0 1).re = ‖X 0 1‖ ^ 2 := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.mul_re] at hnorm hnorm'
    linarith
  have hdiff_sq : (hX.eigenvalues 0 - hX.eigenvalues 1) ^ 2 =
      ((X 0 0 - X 1 1).re) ^ 2 + 4 * ‖X 0 1‖ ^ 2 := by
    have h1 : (hX.eigenvalues 0 - hX.eigenvalues 1) ^ 2 =
        2 * (hX.eigenvalues 0 ^ 2 + hX.eigenvalues 1 ^ 2) - (hX.eigenvalues 0 + hX.eigenvalues 1) ^ 2 := by ring
    rw [h1, htr2, htr2_exp, htr]
    simp only [Complex.sub_re, Complex.add_re]
    ring
  rw [hs1, ← hdiff_sq]
  have hge : |hX.eigenvalues 0 - hX.eigenvalues 1| ≤ |hX.eigenvalues 0| + |hX.eigenvalues 1| := by
    simpa [sub_eq_add_neg] using abs_add_le (hX.eigenvalues 0) (-hX.eigenvalues 1)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hge 2
  simpa [sq_abs] using hsq

/-- **Theorem 2 Boundary Witnesses (`k = 3` and `k = 4` Failures Even on PSD `0 ≤ H ≤ S`):**
At rational `S = diag(1, 1/4)` and `H = (1/17) !![1, 2; 2, 4]` (`0 ≤ H ≤ S`),
BOTH `‖S³ - 2H³‖_{S_1} > ‖S³‖_{S_1}` and `‖S⁴ - 2H⁴‖_{S_1} > ‖S⁴‖_{S_1}` hold. -/
theorem hermitian_sandwich_pow3_pow4_psd_counterexamples :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (1 / 4 : ℂ)]
    let H : Matrix (Fin 2) (Fin 2) ℂ := (1 / 17 : ℂ) • !![1, 2; 2, 4]
    S.PosSemidef ∧ H.PosSemidef ∧ (S - H).PosSemidef ∧
      matrixSchattenNorm 1 (S ^ 3) < matrixSchattenNorm 1 (S ^ 3 - (2 : ℂ) • H ^ 3) ∧
      matrixSchattenNorm 1 (S ^ 4) < matrixSchattenNorm 1 (S ^ 4 - (2 : ℂ) • H ^ 4) := by
  intro S H
  have hS : S.PosSemidef := by
    have hfac : S = !![(1 : ℂ), 0; 0, (1 / 2 : ℂ)]ᴴ * !![(1 : ℂ), 0; 0, (1 / 2 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hH : H.PosSemidef := by
    have hfac : H = (1 / 17 : ℝ) • (!![(1 : ℂ), 2; 0, 0]ᴴ * !![(1 : ℂ), 2; 0, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.real_smul, map_ofNat]
      norm_num
    rw [hfac]; exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  have hSH : (S - H).PosSemidef := by
    have hfac : S - H = (1 / 17 : ℝ) • (!![(4 : ℂ), -(1 / 2 : ℂ); 0, 0]ᴴ * !![(4 : ℂ), -(1 / 2 : ℂ); 0, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.real_smul, map_ofNat] <;> norm_num
    rw [hfac]; exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  -- `H` is rank-1 with `H² = (5/17) H`, making `H³` and `H⁴` immediate!
  have hH2 : H * H = (5 / 17 : ℂ) • H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH3 : H ^ 3 = (25 / 289 : ℂ) • H := by
    rw [pow_succ, pow_two, hH2, Matrix.smul_mul, hH2, smul_smul]; norm_num
  have hH4 : H ^ 4 = (125 / 4913 : ℂ) • H := by
    rw [pow_succ, hH3, Matrix.smul_mul, hH2, smul_smul]; norm_num
  have hS3 : S ^ 3 = Matrix.diagonal ![(1 : ℂ), (1 / 64 : ℂ)] := by
    have hSd : S = Matrix.diagonal ![(1 : ℂ), (1 / 4 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.diagonal]
    rw [hSd, Matrix.diagonal_pow]
    congr 1; ext i; fin_cases i <;> simp
    norm_num
  have hS4 : S ^ 4 = Matrix.diagonal ![(1 : ℂ), (1 / 256 : ℂ)] := by
    have hSd : S = Matrix.diagonal ![(1 : ℂ), (1 / 4 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.diagonal]
    rw [hSd, Matrix.diagonal_pow]
    congr 1; ext i; fin_cases i <;> simp
    norm_num
  have hS3_norm : matrixSchattenNorm 1 (S ^ 3) = 65 / 64 := by
    have h1 := matrixSchattenNorm_rpow_diagonal (p := 1) (by norm_num) ![(1 : ℂ), (1 / 64 : ℂ)]
    rw [← hS3, Real.rpow_one, Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_one, Real.rpow_one, norm_div, Complex.norm_ofNat] at h1
    linarith
  have hS4_norm : matrixSchattenNorm 1 (S ^ 4) = 257 / 256 := by
    have h1 := matrixSchattenNorm_rpow_diagonal (p := 1) (by norm_num) ![(1 : ℂ), (1 / 256 : ℂ)]
    rw [← hS4, Real.rpow_one, Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_one, Real.rpow_one, norm_div, Complex.norm_ofNat] at h1
    linarith
  have hX3_herm : (S ^ 3 - (2 : ℂ) • H ^ 3).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_pow, Matrix.conjTranspose_pow, hS.isHermitian.eq, hH.isHermitian.eq]
    simp
  have hX4_herm : (S ^ 4 - (2 : ℂ) • H ^ 4).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_pow, Matrix.conjTranspose_pow, hS.isHermitian.eq, hH.isHermitian.eq]
    simp
  refine ⟨hS, hH, hSH, ?_, ?_⟩
  · have hlb := schatten1_sq_ge_diff_diag_offdiag hX3_herm
    have h00 : ((S ^ 3 - (2 : ℂ) • H ^ 3) 0 0 - (S ^ 3 - (2 : ℂ) • H ^ 3) 1 1).re =
        (63 / 64 : ℝ) + 150 / 4913 := by
      rw [hS3, hH3]; simp [H, Matrix.diagonal]; norm_num
    have h01 : ‖(S ^ 3 - (2 : ℂ) • H ^ 3) 0 1‖ = (100 / 4913 : ℝ) := by
      rw [hS3, hH3]; simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        zero_ne_one, ↓reduceIte, zero_sub, norm_neg,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have : (2 : ℂ) * ((25 / 289 : ℂ) * ((1 / 17 : ℂ) * 2)) = ((100 / 4913 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [h00, h01] at hlb
    have hsq_lt : (65 / 64 : ℝ) ^ 2 < matrixSchattenNorm 1 (S ^ 3 - (2 : ℂ) • H ^ 3) ^ 2 := by
      nlinarith
    rw [hS3_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (matrixSchattenNorm_nonneg 1 _) hsq_lt
  · have hlb := schatten1_sq_ge_diff_diag_offdiag hX4_herm
    have h00 : ((S ^ 4 - (2 : ℂ) • H ^ 4) 0 0 - (S ^ 4 - (2 : ℂ) • H ^ 4) 1 1).re =
        (255 / 256 : ℝ) + 750 / 83521 := by
      rw [hS4, hH4]; simp [H, Matrix.diagonal]; norm_num
    have h01 : ‖(S ^ 4 - (2 : ℂ) • H ^ 4) 0 1‖ = (500 / 83521 : ℝ) := by
      rw [hS4, hH4]; simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        zero_ne_one, ↓reduceIte, zero_sub, norm_neg,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have : (2 : ℂ) * ((125 / 4913 : ℂ) * ((1 / 17 : ℂ) * 2)) = ((500 / 83521 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [h00, h01] at hlb
    have hsq_lt : (257 / 256 : ℝ) ^ 2 < matrixSchattenNorm 1 (S ^ 4 - (2 : ℂ) • H ^ 4) ^ 2 := by
      nlinarith
    rw [hS4_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (matrixSchattenNorm_nonneg 1 _) hsq_lt

/-- **Theorem 2 Boundary Witness (`d = 3` Non-Hermitian Unitary Failure `23/21 > 1`):**
For `S = diag(4, 2, 1)` (`R = diag(2, √2, 1)`) and the cyclic-shift unitary (Cayley transform of
skew `(1, -1, 1)`) `U = !![0, 0, 1; 1, 0, 0; 0, 1, 0]`, `R (S - 2 U S Uᴴ) R = diag(8, -12, -3)`
gives `‖R (S - 2 U S Uᴴ) R‖_{S_1} = 23 > 21 = ‖S²‖_{S_1}`. -/
theorem hermitian_sandwich_d3_cayley_unitary_counterexample :
    let S : Matrix (Fin 3) (Fin 3) ℂ := !![4, 0, 0; 0, 2, 0; 0, 0, 1]
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![2, 0, 0; 0, (Real.sqrt 2 : ℂ), 0; 0, 0, 1]
    let U : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    let M := R * (S - (2 : ℂ) • (U * S * Uᴴ)) * R
    R * R = S ∧ Uᴴ * U = 1 ∧ M = Matrix.diagonal ![(8 : ℂ), -12, -3] ∧
      matrixSchattenNorm 1 M = 23 ∧ matrixSchattenNorm 1 (S * S) = 21 ∧
      matrixSchattenNorm 1 (S * S) < matrixSchattenNorm 1 M := by
  intro S R U M
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hRR : R * R = S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, S, Matrix.mul_apply, Fin.sum_univ_three, hsq]
    norm_num
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hUSU : U * S * Uᴴ = !![(1 : ℂ), 0, 0; 0, 4, 0; 0, 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, S, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hM : M = Matrix.diagonal ![(8 : ℂ), -12, -3] := by
    dsimp only [M]
    rw [hUSU]
    have h11 : (Real.sqrt 2 : ℂ) * (2 - 2 * 4) * (Real.sqrt 2 : ℂ) = -12 := by
      calc (Real.sqrt 2 : ℂ) * (2 - 2 * 4) * (Real.sqrt 2 : ℂ)
          = -6 * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
        _ = -6 * 2 := by rw [hsq]
        _ = -12 := by norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, S, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_three, h11] <;> norm_num
  have hS2 : S * S = Matrix.diagonal ![(16 : ℂ), 4, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM1 : matrixSchattenNorm 1 M = 23 := by
    have h1 := matrixSchattenNorm_rpow_diagonal (p := 1) (by norm_num) ![(8 : ℂ), -12, -3]
    rw [← hM, Real.rpow_one, Fin.sum_univ_three] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, norm_neg, Complex.norm_ofNat, Real.rpow_one] at h1
    linarith
  have hS1 : matrixSchattenNorm 1 (S * S) = 21 := by
    have h1 := matrixSchattenNorm_rpow_diagonal (p := 1) (by norm_num) ![(16 : ℂ), 4, 1]
    rw [← hS2, Real.rpow_one, Fin.sum_univ_three] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.norm_ofNat, norm_one, Real.rpow_one] at h1
    linarith
  exact ⟨hRR, hU, hM, hM1, hS1, by linarith⟩

/-- **Theorem 2(iii) (Genuine Boundary Counterexamples):**
Combines all three nontrivial boundary failures of Theorem 2:
(1) Unsymmetrized `S_p` failure (`S = diag(1, 2)`, `T = E₂₁`, `p ∈ {1, 2, 3, 4}`);
(2) Higher-power PSD sandwich failure (`0 ≤ H ≤ S` at `k = 3, 4`);
(3) `n = 3` cyclic-shift unitary-conjugation failure (`23 > 21`). -/
theorem schatten_boundary_counterexamples :
    (let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
     let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt 2 : ℂ)]
     let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
     let W := R * T * R
     let P := Wᴴ * W
     S.PosSemidef ∧ R.IsHermitian ∧ R * R = S ∧ (1 - T * Tᴴ).PosSemidef ∧
     ∀ p ∈ ({(1 : ℝ), 2, 3, 4} : Finset ℝ),
       matrixSchattenNorm p (S * S) ^ p < matrixSchattenNorm p (S * S - (2 : ℂ) • P) ^ p) ∧
    (let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (1 / 4 : ℂ)]
     let H : Matrix (Fin 2) (Fin 2) ℂ := (1 / 17 : ℂ) • !![1, 2; 2, 4]
     S.PosSemidef ∧ H.PosSemidef ∧ (S - H).PosSemidef ∧
       matrixSchattenNorm 1 (S ^ 3) < matrixSchattenNorm 1 (S ^ 3 - (2 : ℂ) • H ^ 3) ∧
       matrixSchattenNorm 1 (S ^ 4) < matrixSchattenNorm 1 (S ^ 4 - (2 : ℂ) • H ^ 4)) ∧
    (let S : Matrix (Fin 3) (Fin 3) ℂ := !![4, 0, 0; 0, 2, 0; 0, 0, 1]
     let R : Matrix (Fin 3) (Fin 3) ℂ := !![2, 0, 0; 0, (Real.sqrt 2 : ℂ), 0; 0, 0, 1]
     let U : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
     let M := R * (S - (2 : ℂ) • (U * S * Uᴴ)) * R
     R * R = S ∧ Uᴴ * U = 1 ∧ M = Matrix.diagonal ![(8 : ℂ), -12, -3] ∧
       matrixSchattenNorm 1 M = 23 ∧ matrixSchattenNorm 1 (S * S) = 21 ∧
       matrixSchattenNorm 1 (S * S) < matrixSchattenNorm 1 M) :=
  ⟨unsymmetrized_sp_witnesses_schatten,
   hermitian_sandwich_pow3_pow4_psd_counterexamples,
   hermitian_sandwich_d3_cayley_unitary_counterexample⟩

end Theorem2BoundaryWitnesses

/-! ## Concrete Non-Vacuity Witnesses -/

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; -1, 3]
    (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
      trinomialQuarticSum A B C := by
  have h := integer_psd_trinomial_violation
  exact noncommutative_trinomial_eight_ninths_psd h.1 h.2.1 h.2.2.1

example :
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let A1 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
    let A2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let A3 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
    let S := A0 + A1 + A2 + A3
    (13 / 16 : ℝ) * ((S * S * S * S).trace).re ≤ multinomial4QuarticSum A0 A1 A2 A3 := by
  have h := multinomial4_planar_4gon_sharpness_psd
  exact multinomial4_13_16_bound_psd h.1 h.2.1 h.2.2.1 h.2.2.2.1

end MatrixInequalities
