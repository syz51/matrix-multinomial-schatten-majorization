import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Four self-contained headline corollaries stated **directly in raw Mathlib primitives**
(`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `IsHermitian.eigenvalues₀`)
with zero custom wrapper definitions from `Defs.lean` in the theorem statements, so any
external auditor can verify the paper's flagship theorems in five minutes.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities.Headline

/-- **Headline Theorem 1 (Sharp Noncommutative Matrix Trinomial `8/9` Bound & Attainment):**
For every finite `n` and every triple of complex PSD matrices `A, B, C : Matrix n n ℂ`,
`(8/9) Re tr((A + B + C)⁴) ≤ ∑_{a+b+c=4} C(4; a, b, c) Re tr(A^a B^b C^c)`,
with exact attainment on `2 × 2` matrices (`A + B + C = I₂`, ratio `8/9`). -/
theorem elementary_trinomial_eight_ninths :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℂ},
      A.PosSemidef → B.PosSemidef → C.PosSemidef →
      (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
        ((A * A * A * A).trace).re + ((B * B * B * B).trace).re + ((C * C * C * C).trace).re
        + 4 * ((A * A * A * B).trace).re + 4 * ((A * B * B * B).trace).re
        + 4 * ((A * A * A * C).trace).re + 4 * ((A * C * C * C).trace).re
        + 4 * ((B * B * B * C).trace).re + 4 * ((B * C * C * C).trace).re
        + 6 * ((A * A * B * B).trace).re + 6 * ((A * A * C * C).trace).re + 6 * ((B * B * C * C).trace).re
        + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re) ∧
    (∃ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A + B + C = 1 ∧
      ((A * A * A * A).trace).re + ((B * B * B * B).trace).re + ((C * C * C * C).trace).re
        + 4 * ((A * A * A * B).trace).re + 4 * ((A * B * B * B).trace).re
        + 4 * ((A * A * A * C).trace).re + 4 * ((A * C * C * C).trace).re
        + 4 * ((B * B * B * C).trace).re + 4 * ((B * C * C * C).trace).re
        + 6 * ((A * A * B * B).trace).re + 6 * ((A * A * C * C).trace).re + 6 * ((B * B * C * C).trace).re
        + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re =
        (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re) := by
  refine ⟨fun hA hB hC => MatrixInequalities.noncommutative_trinomial_eight_ninths_psd hA hB hC, ?_⟩
  have hw := MatrixInequalities.mercedes_benz_povm_sharpness_psd
  dsimp only at hw
  rcases hw with ⟨h0, h1, h2, hsum, htr, hM3⟩
  refine ⟨_, _, _, h0, h1, h2, hsum, ?_⟩
  change trinomialQuarticSum _ _ _ = _
  rw [hM3, htr]
  norm_num

/-- **Headline Theorem 2 (Sharp Four-Matrix Multinomial `13/16` Bound & Attainment):**
For every finite `n` and every quadruple of complex PSD matrices `A₀, A₁, A₂, A₃ : Matrix n n ℂ`,
`(13/16) Re tr((A₀ + A₁ + A₂ + A₃)⁴) ≤ M₄^ord(A₀, A₁, A₂, A₃)`, with exact attainment on `2 × 2`. -/
theorem elementary_multinomial4_thirteen_sixteenths :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B C D : Matrix n n ℂ},
      A.PosSemidef → B.PosSemidef → C.PosSemidef → D.PosSemidef →
      let S := A + B + C + D
      (13 / 16 : ℝ) * ((S * S * S * S).trace).re ≤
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
        + 24 * ((A * B * C * D).trace).re) ∧
    (∃ (A B C D : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ D.PosSemidef ∧
      A + B + C + D = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      let S := A + B + C + D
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
      + 24 * ((A * B * C * D).trace).re = (13 / 16 : ℝ) * ((S * S * S * S).trace).re) := by
  refine ⟨fun hA hB hC hD => MatrixInequalities.multinomial4_13_16_bound_psd hA hB hC hD, ?_⟩
  have hw := MatrixInequalities.multinomial4_planar_4gon_sharpness_psd
  dsimp only at hw
  rcases hw with ⟨h0, h1, h2, h3, hsum, _htr, _h26, heq⟩
  exact ⟨_, _, _, _, h0, h1, h2, h3, hsum, heq⟩

/-- **Headline Theorem 3 (Frobenius Contraction Self-Commutator Parallelogram & Attainment):**
For every finite `n`, Hermitian `R` (`S = R² ≥ 0`), and contraction `T` (`1 - T Tᴴ ≥ 0`),
with `W = R T R`, `P = Wᴴ W`, `Q = W Wᴴ`:
`‖P - Q‖_F² + ‖S² - P - Q‖_F² ≤ Re tr(S⁴)`, with exact equality at `S = I₂, T = E₁₂`. -/
theorem elementary_contraction_frobenius_parallelogram :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {R T : Matrix n n ℂ},
      R.IsHermitian → (1 - T * Tᴴ).PosSemidef →
      let S := R * R
      let W := R * T * R
      let P := Wᴴ * W
      let Q := W * Wᴴ
      (((P - Q)ᴴ * (P - Q)).trace).re + (((S * S - P - Q)ᴴ * (S * S - P - Q)).trace).re ≤
        ((S * S * S * S).trace).re) ∧
    (∃ (R T : Matrix (Fin 2) (Fin 2) ℂ),
      R.IsHermitian ∧ (1 - T * Tᴴ).PosSemidef ∧
      let S := R * R
      let W := R * T * R
      let P := Wᴴ * W
      let Q := W * Wᴴ
      (((P - Q)ᴴ * (P - Q)).trace).re + (((S * S - P - Q)ᴴ * (S * S - P - Q)).trace).re =
        ((S * S * S * S).trace).re) := by
  refine ⟨fun hR hT => MatrixInequalities.contraction_self_commutator_parallelogram hR hT, ?_⟩
  have hw := MatrixInequalities.contraction_parallelogram_sharp_witness
  dsimp only at hw
  refine ⟨1, !![0, 1; 0, 0], Matrix.isHermitian_one, ?_, ?_⟩
  · have hM : (1 - !![(0 : ℂ), 1; 0, 0] * !![(0 : ℂ), 1; 0, 0]ᴴ : Matrix (Fin 2) (Fin 2) ℂ) =
        !![0, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hM]
    have hEq : (!![(0 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
        !![(0 : ℂ), 0; 0, 1]ᴴ * !![(0 : ℂ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · change frobSq _ + frobSq _ = _
    linarith [hw.1, hw.2.1, hw.2.2]

/-- **Headline Theorem 4 (Hermitian Sandwich Spectral-Mirror & Frobenius Bounds):**
For every finite `n`, PSD `S`, and Hermitian `H` with `S ± H ≥ 0`:
(i) `Re tr((S² - 2 H²)²) ≤ Re tr(S⁴)`, and
(ii) for every `j`, `λ_j(S² - 2 H²) ≤ λ_j(S²)` and `λ_j(2 H² - S²) ≤ λ_j(S²)`. -/
theorem elementary_hermitian_sandwich_spectral_and_frob {n : Type*} [Fintype n] [DecidableEq n]
    {S H : Matrix n n ℂ} (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef) :
    ((((S * S - (2 : ℂ) • (H * H))ᴴ * (S * S - (2 : ℂ) • (H * H))).trace).re ≤
      ((S * S * S * S).trace).re) ∧
    (∃ (hSub : (S * S - (2 : ℂ) • (H * H)).IsHermitian)
       (hMir : ((2 : ℂ) • (H * H) - S * S).IsHermitian)
       (hS2 : (S * S).IsHermitian),
      ∀ j : Fin (Fintype.card n),
        hSub.eigenvalues₀ j ≤ hS2.eigenvalues₀ j ∧ hMir.eigenvalues₀ j ≤ hS2.eigenvalues₀ j) := by
  obtain ⟨R, T, hRh, hTh, hRR, hTcon, hHfac⟩ :=
    MatrixInequalities.LibF.hermitian_sandwich_douglas_factorization hS hH hplus hminus
  have hTcon' : (1 - T * Tᴴ).PosSemidef := by simpa [hTh.eq] using hTcon
  have hW : (R * T * R)ᴴ = R * T * R := by rw [hHfac, hH.eq]
  have hP : (R * T * R)ᴴ * (R * T * R) = H * H := by rw [hW, hHfac]
  have hQ : (R * T * R) * (R * T * R)ᴴ = H * H := by rw [hW, hHfac]
  have hsub : S * S - H * H - H * H = S * S - (2 : ℂ) • (H * H) := by
    ext i j; simp [two_smul, sub_eq_add_neg, add_assoc]
  refine ⟨?_, ?_⟩
  · have hpar := MatrixInequalities.contraction_self_commutator_parallelogram hRh hTcon'
    dsimp only at hpar
    rw [hRR, hP, hQ, sub_self, hsub] at hpar
    have hzero : frobSq (0 : Matrix n n ℂ) = 0 := by simp [frobSq]
    rw [hzero, zero_add] at hpar
    exact hpar
  · have hS2 : (S * S).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS.isHermitian.eq]
    have hH2 : (H * H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
    have h2H2 : ((2 : ℂ) • (H * H)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH2.eq]; simp
    have hSub : (S * S - (2 : ℂ) • (H * H)).IsHermitian := hS2.sub h2H2
    have hMir : ((2 : ℂ) • (H * H) - S * S).IsHermitian := h2H2.sub hS2
    refine ⟨hSub, hMir, hS2, fun j => ?_⟩
    have h := MatrixInequalities.mirror_eigenvalues₀_le_of_sqrt hRh hRR hTcon
      (by simpa only [hP] using hSub) (by simpa only [hP] using hMir) hS2 j
    simpa only [hP] using h

end MatrixInequalities.Headline
