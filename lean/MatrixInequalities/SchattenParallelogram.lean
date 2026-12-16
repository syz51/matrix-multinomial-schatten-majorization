import MatrixInequalities.MultinomialCore
import MatrixInequalities.SchattenCore
import MatrixInequalities.Multinomial4NCSOS
import MatrixInequalities.LibF.CourantFischerMirror
import MatrixInequalities.LibF.KyFanDominance
import MatrixInequalities.LibF.MatrixSchatten
import MatrixInequalities.LibF.SchattenParallelogramBridge

/-!
# Raw `PosSemidef` Contraction Parallelogram & Schatten `S_p` (`1 ≤ p ≤ ∞`)

Closes Theorem 1 and Theorems 1–2 directly on raw `A.PosSemidef` / `B.PosSemidef`
and exact Schatten `S_p` (`1 ≤ p ≤ ∞`) norms via `LibF`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open MatrixInequalities.LibF MatrixInequalities.LibOp

universe u

namespace MatrixInequalities

/-! ## Part 1: Raw `PosSemidef` Contraction Parallelogram & Spectral Mirror -/

section RawPosSemidefParallelogram

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma psdSqrt_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).IsHermitian := by
  unfold psdSqrt Matrix.IsHermitian
  rw [Unitary.conjStarAlgAut_apply]
  have hdiag :
      (Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)))ᴴ =
        Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hdiag,
    show (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ))ᴴ =
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) from star_star _,
    mul_assoc]
  rfl

lemma psdSqrt_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have heig : ∀ i : n, 0 ≤ hA.isHermitian.eigenvalues i :=
    hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA
  have hsq :
      (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) *
        (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) =
      (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (heig i)]
  rw [hsq, ← hA.isHermitian.spectral_theorem]

/-- **Theorem 1 :**
For any `S ≥ 0` and contraction `T` (`1 - T Tᴴ ≥ 0`), with `R = S^{1/2}`, `W = R T R`,
`P = Wᴴ W`, `Q = W Wᴴ`: `‖P - Q‖_F² + ‖S² - P - Q‖_F² ≤ Re tr(S⁴)`. -/
theorem contraction_self_commutator_parallelogram_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    frobSq (P - Q) + frobSq (S * S - P - Q) ≤ ((S * S * S * S).trace).re := by
  intro R W P Q
  have hR : R.IsHermitian := psdSqrt_isHermitian hS
  have hRR : R * R = S := psdSqrt_mul_self hS
  have h := contraction_self_commutator_parallelogram hR hT
  dsimp only at h
  simpa only [R, W, P, Q, hRR] using h

/-- Generalized spectral mirror eigenvalue bounds for any Hermitian square root `R` (`R * R = S`)
and contraction `T` (`1 - Tᴴ T ≥ 0`), with `P = (R T R)ᴴ (R T R)`. -/
theorem mirror_eigenvalues₀_le_of_sqrt {n : Type u} [Fintype n] [DecidableEq n]
    {S R T : Matrix n n ℂ} (hR : R.IsHermitian) (hRR : R * R = S)
    (hT : (1 - Tᴴ * T).PosSemidef)
    (hSub : (S * S - (2 : ℂ) • ((R * T * R)ᴴ * (R * T * R))).IsHermitian)
    (hMir : ((2 : ℂ) • ((R * T * R)ᴴ * (R * T * R)) - S * S).IsHermitian)
    (hS2 : (S * S).IsHermitian) (j : Fin (Fintype.card n)) :
    hSub.eigenvalues₀ j ≤ hS2.eigenvalues₀ j ∧ hMir.eigenvalues₀ j ≤ hS2.eigenvalues₀ j := by
  have hMir' : hMir.eigenvalues₀ j ≤ hS2.eigenvalues₀ j := by
    have h1 := mirror_eigenvalues₀_le hR hT
      (by simpa only [hRR] using hMir) (by simpa only [hRR] using hS2) j
    convert h1 using 1 <;> simp only [hRR]
  refine ⟨?_, hMir'⟩
  -- Weyl monotonicity for `S² - 2P ≤ S²`: on the top-`(d - j)` subspace of `S²`, `⟨x, (S² - 2P) x⟩ ≤ ⟨x, S² x⟩ ≤ λ_j(S²) ‖x‖²`.
  let W := R * T * R
  let P := Wᴴ * W
  have hP_psd : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let V : Submodule ℂ (n → ℂ) :=
    Submodule.span ℂ (Set.range fun k : {k : Fin (Fintype.card n) // j.1 ≤ k.1} =>
      (hS2.eigenvectorBasis (e k.1)).ofLp)
  have hcard : Fintype.card {k : Fin (Fintype.card n) // j.1 ≤ k.1} = Fintype.card n - j.1 := by
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter fun k : Fin (Fintype.card n) => j.1 ≤ k.1) =
        Finset.univ \ (Finset.univ.filter fun k : Fin (Fintype.card n) => k.1 < j.1) := by
      ext k; simp [not_lt]
    rw [hset, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin]
    have hlt : (Finset.univ.filter fun k : Fin (Fintype.card n) => k.1 < j.1).card = j.1 := by
      refine Finset.card_bij (fun k _ => k.1)
        (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        |>.trans (Finset.card_range j.1)
    rw [hlt]
  have hli : LinearIndependent ℂ (fun k : {k : Fin (Fintype.card n) // j.1 ≤ k.1} =>
      (hS2.eigenvectorBasis (e k.1)).ofLp) := by
    have hbase : LinearIndependent ℂ (fun i : n => (hS2.eigenvectorBasis i).ofLp) := by
      have h1 := hS2.eigenvectorBasis.toBasis.linearIndependent
      exact h1.map' (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap (LinearEquiv.ker _)
    exact hbase.comp (fun k : {k : Fin (Fintype.card n) // j.1 ≤ k.1} => e k.1)
      (fun a b h => Subtype.ext (e.injective h))
  have hdim : Fintype.card n - j.1 ≤ Module.finrank ℂ V := by
    rw [finrank_span_eq_card hli, hcard]
  refine eigenvalues₀_le_of_subspace hSub j V hdim fun x hx => ?_
  have hP_nn : 0 ≤ (star x ⬝ᵥ (P *ᵥ x)).re := posSemidef_quad_re_nonneg hP_psd x
  have hsub_le : (star x ⬝ᵥ ((S * S - (2 : ℂ) • P) *ᵥ x)).re ≤ (star x ⬝ᵥ ((S * S) *ᵥ x)).re := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hS2_le : (star x ⬝ᵥ ((S * S) *ᵥ x)).re ≤ hS2.eigenvalues₀ j * (star x ⬝ᵥ x).re := by
    -- Express `x ∈ V` as a linear combination of eigenvectors `k ≥ j`
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have horth : ∀ p q : {k : Fin (Fintype.card n) // j.1 ≤ k.1},
        star (hS2.eigenvectorBasis (e p.1)).ofLp ⬝ᵥ (hS2.eigenvectorBasis (e q.1)).ofLp =
          if p = q then 1 else 0 := by
      intro p q
      have h1 : inner ℂ (hS2.eigenvectorBasis (e p.1)) (hS2.eigenvectorBasis (e q.1)) =
          if e p.1 = e q.1 then 1 else 0 :=
        orthonormal_iff_ite.mp hS2.eigenvectorBasis.orthonormal (e p.1) (e q.1)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      rw [h1]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : e p.1 ≠ e q.1 := fun h => hpq (Subtype.ext (e.injective h))
        simp [hpq, hne]
    have hnorm : (star (∑ k, c k • (hS2.eigenvectorBasis (e k.1)).ofLp) ⬝ᵥ
        (∑ k, c k • (hS2.eigenvectorBasis (e k.1)).ofLp)).re =
        ∑ k, ‖c k‖ ^ 2 := by
      rw [star_sum, sum_dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [dotProduct_sum, Complex.re_sum, Finset.sum_eq_single p]
      · simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth p p,
          ↓reduceIte, mul_one, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      · intro q _ hqp
        simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth p q,
          Ne.symm hqp, ↓reduceIte, mul_zero, Complex.zero_re]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hquad : (star (∑ k, c k • (hS2.eigenvectorBasis (e k.1)).ofLp) ⬝ᵥ
        ((S * S) *ᵥ (∑ k, c k • (hS2.eigenvectorBasis (e k.1)).ofLp))).re =
        ∑ k, hS2.eigenvalues₀ k.1 * ‖c k‖ ^ 2 := by
      rw [Matrix.mulVec_sum, star_sum, sum_dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [dotProduct_sum, Complex.re_sum, Finset.sum_eq_single p]
      · rw [Matrix.mulVec_smul, hS2.mulVec_eigenvectorBasis (e p.1)]
        have hev : hS2.eigenvalues (e p.1) = hS2.eigenvalues₀ p.1 := by
          simp [Matrix.IsHermitian.eigenvalues, e]
        rw [hev]
        simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.real_smul,
          horth p p, ↓reduceIte, mul_one]
        have hmul : c p * ((hS2.eigenvalues₀ p.1 : ℂ) * star (c p)) =
            ((hS2.eigenvalues₀ p.1 * ‖c p‖ ^ 2 : ℝ) : ℂ) := by
          have hc : c p * star (c p) = ((‖c p‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
          calc c p * ((hS2.eigenvalues₀ p.1 : ℂ) * star (c p))
              = (c p * star (c p)) * (hS2.eigenvalues₀ p.1 : ℂ) := by ring
            _ = ((‖c p‖ ^ 2 : ℝ) : ℂ) * (hS2.eigenvalues₀ p.1 : ℂ) := by rw [hc]
            _ = ((hS2.eigenvalues₀ p.1 * ‖c p‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hmul, Complex.ofReal_re]
      · intro q _ hqp
        rw [Matrix.mulVec_smul, hS2.mulVec_eigenvectorBasis (e q.1)]
        simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.real_smul,
          horth p q, Ne.symm hqp, ↓reduceIte, mul_zero, Complex.zero_re]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hquad, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hanti : hS2.eigenvalues₀ k.1 ≤ hS2.eigenvalues₀ j :=
      hS2.eigenvalues₀_antitone k.2
    exact mul_le_mul_of_nonneg_right hanti (sq_nonneg _)
  exact hsub_le.trans hS2_le

/-- **Theorem 2(ii) Spectral Mirror Eigenvalue Bounds (`S ≥ 0`, `1 - Tᴴ T ≥ 0`):**
Proves Hermiticity of `S² - 2 P`, `2 P - S²`, and `S²` (`P = (S^{1/2} T S^{1/2})ᴴ (S^{1/2} T S^{1/2})`),
and certifies the nontrivial Courant–Fischer mirror bound `λ_j(2 P - S²) ≤ λ_j(S²)` alongside the
immediate Weyl-monotonicity upper bound `λ_j(S² - 2 P) ≤ λ_j(S²)` (from `P ≥ 0`) for every `j`. -/
theorem mirror_eigenvalues₀_le_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - Tᴴ * T).PosSemidef) :
    ∃ (hSub : (S * S - (2 : ℂ) • ((psdSqrt hS * T * psdSqrt hS)ᴴ * (psdSqrt hS * T * psdSqrt hS))).IsHermitian)
      (hMir : ((2 : ℂ) • ((psdSqrt hS * T * psdSqrt hS)ᴴ * (psdSqrt hS * T * psdSqrt hS)) - S * S).IsHermitian)
      (hS2 : (S * S).IsHermitian),
      ∀ j : Fin (Fintype.card n),
        hSub.eigenvalues₀ j ≤ hS2.eigenvalues₀ j ∧ hMir.eigenvalues₀ j ≤ hS2.eigenvalues₀ j := by
  have hS2 : (S * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS.isHermitian.eq]
  have hP : ((psdSqrt hS * T * psdSqrt hS)ᴴ * (psdSqrt hS * T * psdSqrt hS)).IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  have h2P : ((2 : ℂ) • ((psdSqrt hS * T * psdSqrt hS)ᴴ * (psdSqrt hS * T * psdSqrt hS))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hP.eq]; simp
  refine ⟨hS2.sub h2P, h2P.sub hS2, hS2, fun j =>
    mirror_eigenvalues₀_le_of_sqrt (psdSqrt_isHermitian hS) (psdSqrt_mul_self hS) hT
      (hS2.sub h2P) (h2P.sub hS2) hS2 j⟩

/-- **Theorem 3 :** -/
theorem contraction_parallelogram_schatten_ge_two_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef)
    {p : ℝ} (hp : 2 ≤ p) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    matrixSchattenNorm p (S * S - P - Q) ^ p + matrixSchattenNorm p (P - Q) ^ p ≤
      matrixSchattenNorm p (S * S) ^ p := by
  intro R W P Q
  have h := contraction_parallelogram_schatten_ge_two (psdSqrt_isHermitian hS) hT hp
  dsimp only at h
  simpa only [R, W, P, Q, psdSqrt_mul_self hS] using h

/-- **Theorem 3 Dual :** -/
theorem contraction_parallelogram_schatten_le_two_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef)
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    matrixSchattenNorm p (S * S - P - Q) ^ q + matrixSchattenNorm p (P - Q) ^ q ≤
      matrixSchattenNorm p (S * S) ^ q := by
  intro R W P Q
  have h := contraction_parallelogram_schatten_le_two (psdSqrt_isHermitian hS) hT hp1 hp2 hq hpq
  dsimp only at h
  simpa only [R, W, P, Q, psdSqrt_mul_self hS] using h

/-- **Theorem 3 Endpoint `p = 1` (Raw `PosSemidef` Form):**
`max ‖S² - P - Q‖_{S_1} ‖P - Q‖_{S_1} ≤ ‖S²‖_{S_1}`. -/
theorem contraction_parallelogram_schatten_one_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    max (matrixSchattenNorm 1 (S * S - P - Q)) (matrixSchattenNorm 1 (P - Q)) ≤
      matrixSchattenNorm 1 (S * S) := by
  intro R W P Q
  have hfan := contraction_block_fan_dom (psdSqrt_isHermitian hS) hT (p := 1) le_rfl
  dsimp only at hfan
  rw [psdSqrt_mul_self hS] at hfan
  simp only [Real.rpow_one] at hfan
  set X : Matrix n n ℂ := S * S - (2 : ℂ) • P
  set Y : Matrix n n ℂ := S * S - (2 : ℂ) • Q
  have h1 : matrixSchattenNorm 1 (S * S - P - Q) ≤ matrixSchattenNorm 1 (S * S) := by
    have heq : S * S - P - Q = (2 : ℂ)⁻¹ • (X + Y) := by
      ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rw [heq, matrixSchattenNorm_smul (by norm_num)]
    have htri := matrixSchattenNorm_add_le (le_refl (1 : ℝ)) X Y
    have hnorm : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hnorm]
    linarith
  have h2 : matrixSchattenNorm 1 (P - Q) ≤ matrixSchattenNorm 1 (S * S) := by
    have heq : P - Q = (2 : ℂ)⁻¹ • (Y - X) := by
      ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rw [heq, matrixSchattenNorm_smul (by norm_num)]
    have htri : matrixSchattenNorm 1 (Y - X) ≤ matrixSchattenNorm 1 Y + matrixSchattenNorm 1 X := by
      rw [sub_eq_add_neg]
      exact (matrixSchattenNorm_add_le (le_refl (1 : ℝ)) Y (-X)).trans_eq (by
        rw [matrixSchattenNorm_neg (by norm_num)])
    have hnorm : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hnorm]
    linarith
  exact max_le h1 h2

/-- **Theorem 3 Endpoint `p = ∞` (Operator Norm, Raw `PosSemidef` Form):**
`max ‖S² - P - Q‖_op ‖P - Q‖_op ≤ ‖S²‖_op` (where `‖M‖_op = matrixSingularValue M 0`). -/
theorem contraction_parallelogram_opNorm_psd {n : Type u} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : (1 - T * Tᴴ).PosSemidef) :
    let R := psdSqrt hS
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    max (matrixSingularValue (S * S - P - Q) 0) (matrixSingularValue (P - Q) 0) ≤
      matrixSingularValue (S * S) 0 := by
  intro R W P Q
  by_cases hcard : Fintype.card n = 0
  · have h0 : ∀ M : Matrix n n ℂ, matrixSingularValue M 0 = 0 := fun M =>
      matrixSingularValue_eq_zero_of_ge M (by omega)
    simp [h0]
  have hk1 : 1 ≤ Fintype.card n := Nat.pos_of_ne_zero hcard
  have hblk := block_hermitian_sandwich_reduction (psdSqrt_isHermitian hS) hT
  dsimp only at hblk
  rw [psdSqrt_mul_self hS] at hblk
  set Sblk : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks S 0 0 S
  set Hblk : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 Wᴴ W 0
  have hSblk_psd : Sblk.PosSemidef := by
    have hfac : Sblk = (Matrix.fromBlocks R 0 0 R)ᴴ * Matrix.fromBlocks R 0 0 R := by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp [Sblk, R, (psdSqrt_isHermitian hS).eq, psdSqrt_mul_self hS]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hHblk_h : Hblk.IsHermitian := by
    rw [Matrix.IsHermitian]
    show (Matrix.fromBlocks (0 : Matrix n n ℂ) Wᴴ W 0)ᴴ = Matrix.fromBlocks 0 Wᴴ W 0
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose]
  have hkf := hermitian_sandwich_kyFan_le hSblk_psd hHblk_h hblk.1 hblk.2.1
    (k := 1) (by rw [Fintype.card_sum]; omega)
  have hkf1 : ∀ (M : Matrix (n ⊕ n) (n ⊕ n) ℂ),
      matrixKyFanNorm M 1 = matrixSingularValue M 0 := fun M => by
    rw [matrixKyFanNorm_eq_sum]; simp
  rw [hkf1, hkf1, hblk.2.2,
    show Sblk * Sblk = Matrix.fromBlocks (S * S) 0 0 (S * S) by
      simp [Sblk, Matrix.fromBlocks_multiply]] at hkf
  -- Operator norm of `fromBlocks A 0 0 B` is `max ‖A‖_op ‖B‖_op` via `matrixSingularValue_zero_eq_opNorm`.
  have hblk_op_le_l : ∀ (A B : Matrix n n ℂ),
      matrixSingularValue A 0 ≤ matrixSingularValue (Matrix.fromBlocks A 0 0 B) 0 := by
    intro A B
    rw [matrixSingularValue_zero_eq_opNorm, matrixSingularValue_zero_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    let z : EuclideanSpace ℂ (n ⊕ n) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
    have hnz : ‖z‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; simp [z, Fintype.sum_sum_type]
    have hmap : ‖matToCLM (Matrix.fromBlocks A 0 0 B) z‖ = ‖matToCLM A x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp [matToCLM_apply, z, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
    calc ‖matToCLM A x‖ = ‖matToCLM (Matrix.fromBlocks A 0 0 B) z‖ := hmap.symm
      _ ≤ ‖matToCLM (Matrix.fromBlocks A 0 0 B)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ = ‖matToCLM (Matrix.fromBlocks A 0 0 B)‖ * ‖x‖ := by rw [hnz]
  have hblk_op_le_r : ∀ (A B : Matrix n n ℂ),
      matrixSingularValue B 0 ≤ matrixSingularValue (Matrix.fromBlocks A 0 0 B) 0 := by
    intro A B
    rw [matrixSingularValue_zero_eq_opNorm, matrixSingularValue_zero_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    let z : EuclideanSpace ℂ (n ⊕ n) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
    have hnz : ‖z‖ = ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; simp [z, Fintype.sum_sum_type]
    have hmap : ‖matToCLM (Matrix.fromBlocks A 0 0 B) z‖ = ‖matToCLM B y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp [matToCLM_apply, z, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
    calc ‖matToCLM B y‖ = ‖matToCLM (Matrix.fromBlocks A 0 0 B) z‖ := hmap.symm
      _ ≤ ‖matToCLM (Matrix.fromBlocks A 0 0 B)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ = ‖matToCLM (Matrix.fromBlocks A 0 0 B)‖ * ‖y‖ := by rw [hnz]
  have hblk_op_eq : matrixSingularValue (Matrix.fromBlocks (S * S) 0 0 (S * S)) 0 ≤
      matrixSingularValue (S * S) 0 := by
    rw [matrixSingularValue_zero_eq_opNorm, matrixSingularValue_zero_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
    let y : EuclideanSpace ℂ n := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
    have hz_eq : z.ofLp = Sum.elim x.ofLp y.ofLp := by ext (i | i) <;> rfl
    have h1 := ContinuousLinearMap.le_opNorm (matToCLM (S * S)) x
    have h2 := ContinuousLinearMap.le_opNorm (matToCLM (S * S)) y
    have hsq_z : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]; rfl
    have hsq_map : ‖matToCLM (Matrix.fromBlocks (S * S) 0 0 (S * S)) z‖ ^ 2 =
        ‖matToCLM (S * S) x‖ ^ 2 + ‖matToCLM (S * S) y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
      simp only [matToCLM_apply, hz_eq, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr]
    have hle_sq : ‖matToCLM (Matrix.fromBlocks (S * S) 0 0 (S * S)) z‖ ^ 2 ≤
        (‖matToCLM (S * S)‖ * ‖z‖) ^ 2 := by
      rw [hsq_map, mul_pow, hsq_z, mul_add]
      have h1sq : ‖matToCLM (S * S) x‖ ^ 2 ≤ ‖matToCLM (S * S)‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : ‖matToCLM (S * S) y‖ ^ 2 ≤ ‖matToCLM (S * S)‖ ^ 2 * ‖y‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    exact le_of_sq_le_sq hle_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set X : Matrix n n ℂ := S * S - (2 : ℂ) • P
  set Y : Matrix n n ℂ := S * S - (2 : ℂ) • Q
  have hX_le : matrixSingularValue X 0 ≤ matrixSingularValue (S * S) 0 :=
    (hblk_op_le_l X Y).trans (hkf.trans hblk_op_eq)
  have hY_le : matrixSingularValue Y 0 ≤ matrixSingularValue (S * S) 0 :=
    (hblk_op_le_r X Y).trans (hkf.trans hblk_op_eq)
  have hop_avg : ∀ (A B : Matrix n n ℂ),
      matrixSingularValue ((2 : ℂ)⁻¹ • (A + B)) 0 ≤
        (matrixSingularValue A 0 + matrixSingularValue B 0) / 2 := by
    intro A B
    rw [matrixSingularValue_zero_eq_opNorm, matrixSingularValue_zero_eq_opNorm,
      matrixSingularValue_zero_eq_opNorm, matToCLM_smul, matToCLM_add, norm_smul]
    have h2 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2]
    have htri := norm_add_le (matToCLM A) (matToCLM B)
    linarith
  have h1 : matrixSingularValue (S * S - P - Q) 0 ≤ matrixSingularValue (S * S) 0 := by
    have heq : S * S - P - Q = (2 : ℂ)⁻¹ • (X + Y) := by
      ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rw [heq]; linarith [hop_avg X Y]
  have h2 : matrixSingularValue (P - Q) 0 ≤ matrixSingularValue (S * S) 0 := by
    have heq : P - Q = (2 : ℂ)⁻¹ • (Y + (-X)) := by
      ext i j; simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.sub_apply, smul_eq_mul]; ring
    rw [heq]
    have hneg : matrixSingularValue (-X) 0 = matrixSingularValue X 0 := by
      rw [matrixSingularValue_zero_eq_opNorm, matrixSingularValue_zero_eq_opNorm, matToCLM_neg, norm_neg]
    linarith [hop_avg Y (-X)]
  exact max_le h1 h2

/-- **Theorem 2(ii) (Full Schatten `S_p` Contraction Parallelogram for `1 ≤ p ≤ ∞` & `p = 2` Attainment):**
For every finite `n`, PSD `S`, and contraction `T` (`1 - T Tᴴ ≥ 0`), with `W = S^{1/2} T S^{1/2}`,
`P = Wᴴ W`, `Q = W Wᴴ`:
- `2 ≤ p < ∞`: `‖S² - P - Q‖_{S_p}^p + ‖P - Q‖_{S_p}^p ≤ ‖S²‖_{S_p}^p`;
- `1 < p ≤ 2` (`p⁻¹ + q⁻¹ = 1`): `‖S² - P - Q‖_{S_p}^q + ‖P - Q‖_{S_p}^q ≤ ‖S²‖_{S_p}^q`;
- `p = 1`: `max ‖S² - P - Q‖_{S_1} ‖P - Q‖_{S_1} ≤ ‖S²‖_{S_1}`;
- `p = ∞`: `max ‖S² - P - Q‖_op ‖P - Q‖_op ≤ ‖S²‖_op`;
with exact `p = 2` attainment at `S = I₂`, `T = E₁₂` (`2 + 0 = 2`). -/
theorem contraction_parallelogram_all_sp_psd :
    (∀ {n : Type u} [Fintype n] [DecidableEq n] {S T : Matrix n n ℂ}
      (hS : S.PosSemidef) (_hT : (1 - T * Tᴴ).PosSemidef),
      let R := psdSqrt hS
      let W := R * T * R
      let P := Wᴴ * W
      let Q := W * Wᴴ
      (∀ {p : ℝ}, 2 ≤ p →
        matrixSchattenNorm p (S * S - P - Q) ^ p + matrixSchattenNorm p (P - Q) ^ p ≤
          matrixSchattenNorm p (S * S) ^ p) ∧
      (∀ {p q : ℝ}, 1 < p → p ≤ 2 → 1 < q → p⁻¹ + q⁻¹ = 1 →
        matrixSchattenNorm p (S * S - P - Q) ^ q + matrixSchattenNorm p (P - Q) ^ q ≤
          matrixSchattenNorm p (S * S) ^ q) ∧
      (max (matrixSchattenNorm 1 (S * S - P - Q)) (matrixSchattenNorm 1 (P - Q)) ≤
        matrixSchattenNorm 1 (S * S)) ∧
      (max (matrixSingularValue (S * S - P - Q) 0) (matrixSingularValue (P - Q) 0) ≤
        matrixSingularValue (S * S) 0)) ∧
    (let R : Matrix (Fin 2) (Fin 2) ℂ := 1
     let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
     let S := R * R
     let W := R * T * R
     let P := Wᴴ * W
     let Q := W * Wᴴ
     frobSq (P - Q) = 2 ∧ frobSq (S * S - P - Q) = 0 ∧ ((S * S * S * S).trace).re = 2) :=
  ⟨fun hS hT =>
    ⟨fun hp => contraction_parallelogram_schatten_ge_two_psd hS hT hp,
     fun hp1 hp2 hq hpq => contraction_parallelogram_schatten_le_two_psd hS hT hp1 hp2 hq hpq,
     contraction_parallelogram_schatten_one_psd hS hT,
     contraction_parallelogram_opNorm_psd hS hT⟩,
   contraction_parallelogram_sharp_witness⟩

/-- **Unsymmetrized `S_p` Counterexample Linked Directly to `matrixSchattenNorm` (`p = 1, 2, 3, 4`):**
At `S = diag(1, 2)`, `T = E₂₁`, `S² - 2P = diag(-3, 4)` strictly violates `‖S² - 2P‖_p^p ≤ ‖S²‖_p^p`
for every `p ∈ {1, 2, 3, 4}`. -/
theorem unsymmetrized_sp_witnesses_schatten :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt 2 : ℂ)]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let W := R * T * R
    let P := Wᴴ * W
    S.PosSemidef ∧ R.IsHermitian ∧ R * R = S ∧ (1 - T * Tᴴ).PosSemidef ∧
    ∀ p ∈ ({(1 : ℝ), 2, 3, 4} : Finset ℝ),
      matrixSchattenNorm p (S * S) ^ p < matrixSchattenNorm p (S * S - (2 : ℂ) • P) ^ p := by
  intro S R T W P
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.conjTranspose_apply]
  have hRR : R * R = S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, S, Matrix.mul_apply, Fin.sum_univ_two, hsq]
  have hS_psd : S.PosSemidef := by
    have h1 : S = Rᴴ * R := by rw [hR_herm.eq, hRR]
    rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have hT_contr : (1 - T * Tᴴ).PosSemidef := by
    let E : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    have hE : (1 : Matrix (Fin 2) (Fin 2) ℂ) - T * Tᴴ = Eᴴ * E := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, E, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.vecMul, dotProduct]
    rw [hE]; exact Matrix.posSemidef_conjTranspose_mul_self E
  refine ⟨hS_psd, hR_herm, hRR, hT_contr, fun p hp => ?_⟩
  have hX : S * S - (2 : ℂ) • P = Matrix.diagonal ![(-3 : ℂ), 4] := by
    have h := unsymmetrized_sp_witnesses_p1_to_p4.1
    rw [hRR] at h
    rw [h]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hS2 : S * S = Matrix.diagonal ![(1 : ℂ), 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hp0 : 0 < p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  rw [hX, hS2, matrixSchattenNorm_rpow_diagonal hp0, matrixSchattenNorm_rpow_diagonal hp0,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_ofNat, norm_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

end RawPosSemidefParallelogram


/-! ## Concrete Non-Vacuity Witness -/

example :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt 2 : ℂ)]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let W := R * T * R
    let P := Wᴴ * W
    matrixSchattenNorm 2 (S * S) ^ (2 : ℝ) <
      matrixSchattenNorm 2 (S * S - (2 : ℂ) • P) ^ (2 : ℝ) :=
  unsymmetrized_sp_witnesses_schatten.2.2.2.2 2 (by simp)

end MatrixInequalities
