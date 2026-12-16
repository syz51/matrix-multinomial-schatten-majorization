import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Four self-contained flagship theorems stated **directly in raw Mathlib primitives**
(`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.trace`, `IsHermitian.eigenvalues`,
`IsHermitian.eigenvalues₀`, `Real.rpow`) with zero custom wrapper definitions from `Defs.lean`
or `LibF` in the theorem statements, so any external auditor can verify all four main results
(including the full `1 ≤ p < ∞` Schatten `S_p` contraction parallelogram and Hermitian sandwich
inequalities via Hermitian eigenvalue `ℓ^p` sums) in five minutes.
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

/-- **Headline Theorem 3 (All-`S_p` Contraction Self-Commutator Parallelogram & Attainment):**
For every finite `n`, Hermitian `R` (`S = R² ≥ 0`), and contraction `T` (`1 - T Tᴴ ≥ 0`),
with `W = R T R`, `P = Wᴴ W`, `Q = W Wᴴ`, the Hermitian matrices `S² - P - Q`, `P - Q`, and `S²`
satisfy the full Schatten `S_p` parallelogram directly in raw Mathlib eigenvalue `ℓ^p` sums:
- `2 ≤ p < ∞`: `∑ |λ_i(S² - P - Q)|^p + ∑ |λ_i(P - Q)|^p ≤ ∑ λ_i(S²)^p`;
- `1 < p ≤ 2` (`p⁻¹ + q⁻¹ = 1`): `(∑ |λ_i(S² - P - Q)|^p)^(q/p) + (∑ |λ_i(P - Q)|^p)^(q/p) ≤ (∑ λ_i(S²)^p)^(q/p)`;
- `p = 1`: `max (∑ |λ_i(S² - P - Q)|) (∑ |λ_i(P - Q)|) ≤ ∑ λ_i(S²)`;
with exact `p = 2` Frobenius attainment at `S = I₂, T = E₁₂`. -/
theorem elementary_contraction_parallelogram_all_sp :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {R T : Matrix n n ℂ},
      R.IsHermitian → (1 - T * Tᴴ).PosSemidef →
      let S := R * R
      let W := R * T * R
      let P := Wᴴ * W
      let Q := W * Wᴴ
      ∃ (hA : (S * S - P - Q).IsHermitian) (hB : (P - Q).IsHermitian) (hS2 : (S * S).IsHermitian),
        (∀ {p : ℝ}, 2 ≤ p →
          (∑ i : n, |hA.eigenvalues i| ^ p) + (∑ i : n, |hB.eigenvalues i| ^ p) ≤
            ∑ i : n, |hS2.eigenvalues i| ^ p) ∧
        (∀ {p q : ℝ}, 1 < p → p ≤ 2 → 1 < q → p⁻¹ + q⁻¹ = 1 →
          (∑ i : n, |hA.eigenvalues i| ^ p) ^ (q / p) +
            (∑ i : n, |hB.eigenvalues i| ^ p) ^ (q / p) ≤
            (∑ i : n, |hS2.eigenvalues i| ^ p) ^ (q / p)) ∧
        (max (∑ i : n, |hA.eigenvalues i|) (∑ i : n, |hB.eigenvalues i|) ≤
          ∑ i : n, |hS2.eigenvalues i|)) ∧
    (∃ (R T : Matrix (Fin 2) (Fin 2) ℂ),
      R.IsHermitian ∧ (1 - T * Tᴴ).PosSemidef ∧
      let S := R * R
      let W := R * T * R
      let P := Wᴴ * W
      let Q := W * Wᴴ
      (((P - Q)ᴴ * (P - Q)).trace).re + (((S * S - P - Q)ᴴ * (S * S - P - Q)).trace).re =
        ((S * S * S * S).trace).re) := by
  refine ⟨fun {n} _ _ {R T} hR hT => ?_, ?_⟩
  · intro S W P Q
    have hSh : S.IsHermitian := by
      rw [Matrix.IsHermitian]; show (R * R)ᴴ = R * R
      rw [Matrix.conjTranspose_mul, hR.eq]
    have hS2 : (S * S).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hSh.eq]
    have hP : P.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian
    have hQ : Q.IsHermitian := by
      have : Q = (Wᴴ)ᴴ * Wᴴ := by simp [Q]
      rw [this]; exact (Matrix.posSemidef_conjTranspose_mul_self Wᴴ).isHermitian
    have hA : (S * S - P - Q).IsHermitian := (hS2.sub hP).sub hQ
    have hB : (P - Q).IsHermitian := hP.sub hQ
    refine ⟨hA, hB, hS2, ?_, ?_, ?_⟩
    · intro p hp
      have hp0 : 0 < p := by linarith
      have hge := MatrixInequalities.LibF.contraction_parallelogram_schatten_ge_two hR hT hp
      dsimp only at hge
      rwa [MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hA hp0,
        MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hB hp0,
        MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hS2 hp0] at hge
    · intro p q hp1 hp2 hq hpq
      have hp0 : 0 < p := by linarith
      have hle := MatrixInequalities.LibF.contraction_parallelogram_schatten_le_two hR hT hp1 hp2 hq hpq
      dsimp only at hle
      have hpow : ∀ {M : Matrix n n ℂ} (hM : M.IsHermitian),
          (∑ i : n, |hM.eigenvalues i| ^ p) ^ (q / p) =
            MatrixInequalities.LibF.matrixSchattenNorm p M ^ q := fun {M} hM => by
        rw [← MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hM hp0,
          ← Real.rpow_mul (MatrixInequalities.LibF.matrixSchattenNorm_nonneg p M),
          mul_div_cancel₀ q hp0.ne']
      rw [hpow hA, hpow hB, hpow hS2]
      exact hle
    · have hfan := MatrixInequalities.LibF.contraction_block_fan_dom hR hT (p := 1) le_rfl
      dsimp only at hfan
      simp only [Real.rpow_one] at hfan
      set X : Matrix n n ℂ := S * S - (2 : ℂ) • P
      set Y : Matrix n n ℂ := S * S - (2 : ℂ) • Q
      have h1 : MatrixInequalities.LibF.matrixSchattenNorm 1 (S * S - P - Q) ≤
          MatrixInequalities.LibF.matrixSchattenNorm 1 (S * S) := by
        have heq : S * S - P - Q = (2 : ℂ)⁻¹ • (X + Y) := by
          ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
        rw [heq, MatrixInequalities.LibF.matrixSchattenNorm_smul (by norm_num)]
        have htri := MatrixInequalities.LibF.matrixSchattenNorm_add_le (le_refl (1 : ℝ)) X Y
        have hnorm : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
        rw [hnorm]; linarith
      have h2 : MatrixInequalities.LibF.matrixSchattenNorm 1 (P - Q) ≤
          MatrixInequalities.LibF.matrixSchattenNorm 1 (S * S) := by
        have heq : P - Q = (2 : ℂ)⁻¹ • (Y - X) := by
          ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
        rw [heq, MatrixInequalities.LibF.matrixSchattenNorm_smul (by norm_num)]
        have htri : MatrixInequalities.LibF.matrixSchattenNorm 1 (Y - X) ≤
            MatrixInequalities.LibF.matrixSchattenNorm 1 Y +
            MatrixInequalities.LibF.matrixSchattenNorm 1 X := by
          rw [sub_eq_add_neg]
          exact (MatrixInequalities.LibF.matrixSchattenNorm_add_le (le_refl (1 : ℝ)) Y (-X)).trans_eq
            (by rw [MatrixInequalities.LibF.matrixSchattenNorm_neg (by norm_num)])
        have hnorm : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
        rw [hnorm]; linarith
      have h1' : ∑ i : n, |hA.eigenvalues i| = MatrixInequalities.LibF.matrixSchattenNorm 1 (S * S - P - Q) := by
        have h := MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hA (p := 1) (by norm_num)
        simp only [Real.rpow_one] at h; exact h.symm
      have h2' : ∑ i : n, |hB.eigenvalues i| = MatrixInequalities.LibF.matrixSchattenNorm 1 (P - Q) := by
        have h := MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hB (p := 1) (by norm_num)
        simp only [Real.rpow_one] at h; exact h.symm
      have h3' : ∑ i : n, |hS2.eigenvalues i| = MatrixInequalities.LibF.matrixSchattenNorm 1 (S * S) := by
        have h := MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hS2 (p := 1) (by norm_num)
        simp only [Real.rpow_one] at h; exact h.symm
      rw [h1', h2', h3']
      exact max_le h1 h2
  · have hw := MatrixInequalities.contraction_parallelogram_sharp_witness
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

/-- **Headline Theorem 4 (All-`S_p` Hermitian Sandwich Dominance & Spectral-Mirror Bounds):**
For every finite `n`, PSD `S`, and Hermitian `H` with `S ± H ≥ 0`:
(i) for every real `p ≥ 1`, `∑_i |λ_i(S² - 2 H²)|^p ≤ ∑_i |λ_i(S²)|^p` (all Schatten `S_p` norms);
(ii) for every `j`, `λ_j(S² - 2 H²) ≤ λ_j(S²)` (Weyl) and `λ_j(2 H² - S²) ≤ λ_j(S²)` (mirror). -/
theorem elementary_hermitian_sandwich_all_sp_and_mirror {n : Type*} [Fintype n] [DecidableEq n]
    {S H : Matrix n n ℂ} (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef) :
    ∃ (hSub : (S * S - (2 : ℂ) • (H * H)).IsHermitian)
       (hMir : ((2 : ℂ) • (H * H) - S * S).IsHermitian)
       (hS2 : (S * S).IsHermitian),
      (∀ {p : ℝ}, 1 ≤ p →
        ∑ i : n, |hSub.eigenvalues i| ^ p ≤ ∑ i : n, |hS2.eigenvalues i| ^ p) ∧
      (∀ j : Fin (Fintype.card n),
        hSub.eigenvalues₀ j ≤ hS2.eigenvalues₀ j ∧ hMir.eigenvalues₀ j ≤ hS2.eigenvalues₀ j) := by
  have hS2 : (S * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS.isHermitian.eq]
  have hH2 : (H * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
  have h2H2 : ((2 : ℂ) • (H * H)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH2.eq]; simp
  have hSub : (S * S - (2 : ℂ) • (H * H)).IsHermitian := hS2.sub h2H2
  have hMir : ((2 : ℂ) • (H * H) - S * S).IsHermitian := h2H2.sub hS2
  refine ⟨hSub, hMir, hS2, ?_, ?_⟩
  · intro p hp
    have hp0 : 0 < p := by linarith
    have hsp := MatrixInequalities.LibF.hermitian_sandwich_schatten_rpow_le hS hH hplus hminus hp
    rwa [MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hSub hp0,
      MatrixInequalities.LibF.matrixSchattenNorm_rpow_hermitian hS2 hp0] at hsp
  · obtain ⟨R, T, hRh, _hTh, hRR, hTcon, hHfac⟩ :=
      MatrixInequalities.LibF.hermitian_sandwich_douglas_factorization hS hH hplus hminus
    have hW : (R * T * R)ᴴ = R * T * R := by rw [hHfac, hH.eq]
    have hP : (R * T * R)ᴴ * (R * T * R) = H * H := by rw [hW, hHfac]
    intro j
    have h := MatrixInequalities.mirror_eigenvalues₀_le_of_sqrt hRh hRR hTcon
      (by simpa only [hP] using hSub) (by simpa only [hP] using hMir) hS2 j
    simpa only [hP] using h

end MatrixInequalities.Headline
