/-
Foundations of `LibF` (`matrix-inequalities`):
Finite-Dimensional Courant–Fischer Min-Max & All-`d` Entrywise Spectral Mirror Bound.

Proves end-to-end from Mathlib + `KyFanDominance` + `SchattenCore`:
1. `antitone_comp_equiv_eq`, `matrixSingularValue_eq_eigenvalues₀_of_posSemidef`,
   `eigenvalues₀_sq_of_posSemidef`.
2. **Courant–Fischer Upper Bound (`eigenvalues₀_le_of_subspace`):**
   if `V ≤ (n → ℂ)` has `finrank V ≥ d - j` and `Re ⟨x, A x⟩ ≤ c ‖x‖²` on `V`, then `λ_j(A) ≤ c`.
3. **Theorem 1 — All-`d` Entrywise Spectral Mirror Bound (`mirror_eigenvalues₀_le`):**
   for Hermitian `R` (`S = R²`), contraction `T` (`1 - Tᴴ T ≥ 0`), `W = R T R`, `P = Wᴴ W`,
   `λ_j(2 P - S²) ≤ λ_j(S²)` for every `j : Fin (Fintype.card n)`.
-/
import MatrixInequalities.LibF.KyFanDominance
import MatrixInequalities.SchattenCore

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section CourantFischerAndMirror

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two antitone bijective reindexings of the same finite real function are identical. -/
theorem antitone_comp_equiv_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → ℝ) (e₁ e₂ : Fin d ≃ ι)
    (h₁ : Antitone (f ∘ e₁)) (h₂ : Antitone (f ∘ e₂)) (k : Fin d) :
    f (e₁ k) = f (e₂ k) := by
  have hle : ∀ (a b : Fin d ≃ ι), Antitone (f ∘ a) → Antitone (f ∘ b) → f (a k) ≤ f (b k) := by
    intro a b ha hb
    by_contra hlt; push Not at hlt
    let S₁ : Finset (Fin d) := Finset.univ.filter (fun i => i.1 ≤ k.1)
    let S₂ : Finset (Fin d) := Finset.univ.filter (fun j => j.1 < k.1)
    have hmap : ∀ i ∈ S₁, b.symm (a i) ∈ S₂ := fun i hi => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge
      have h1 : f (a k) ≤ f (a i) := ha (Fin.le_def.mpr (Finset.mem_filter.mp hi).2)
      have h2 : f (b (b.symm (a i))) ≤ f (b k) := hb (Fin.le_def.mpr hge)
      rw [Equiv.apply_symm_apply] at h2
      linarith
    have hcard_le : S₁.card ≤ S₂.card :=
      Finset.card_le_card_of_injOn (fun i => b.symm (a i)) hmap
        (fun x _ y _ hxy => a.injective (b.symm.injective hxy))
    have hc1 : S₁.card = k.1 + 1 := by
      have hbij : S₁.card = (Finset.range (k.1 + 1)).card :=
        Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) k.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩,
            rfl⟩)
      rw [hbij, Finset.card_range]
    have hc2 : S₂.card = k.1 := by
      have hbij : S₂.card = (Finset.range k.1).card :=
        Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) k.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    omega
  exact le_antisymm (hle e₁ e₂ h₁ h₂) (hle e₂ e₁ h₂ h₁)

/-- For any PSD matrix `S`, its `k`-th singular value equals its `k`-th sorted eigenvalue `λ_k(S)`. -/
theorem matrixSingularValue_eq_eigenvalues₀_of_posSemidef {S : Matrix n n ℂ}
    (hS : S.PosSemidef) (k : Fin (Fintype.card n)) :
    matrixSingularValue S k.1 = hS.isHermitian.eigenvalues₀ k := by
  have hSh : S.IsHermitian := hS.isHermitian
  have hnn : ∀ i : n, 0 ≤ hSh.eigenvalues i := hSh.posSemidef_iff_eigenvalues_nonneg.mp hS
  have heig : ∀ i : n, ((matToCLM S)† ∘L matToCLM S) (hSh.eigenvectorBasis i) =
      ((hSh.eigenvalues i ^ 2 : ℝ) : ℂ) • hSh.eigenvectorBasis i := fun i => by
    rw [← matToCLM_conjTranspose, ← matToCLM_mul, hSh.eq]
    ext a
    rw [matToCLM_apply, ← Matrix.mulVec_mulVec, hSh.mulVec_eigenvectorBasis i, Matrix.mulVec_smul,
      hSh.mulVec_eigenvectorBasis i, smul_smul]
    simp [pow_two]
  obtain ⟨e, _, hlt, _⟩ := exists_equiv_singularValue_eq_sqrt_of_eigenbasis
    (matToCLM S) hSh.eigenvectorBasis (fun i => hSh.eigenvalues i ^ 2) (fun _ => sq_nonneg _) heig
  have hsqrt : ∀ j : Fin (Fintype.card n), matrixSingularValue S j.1 = hSh.eigenvalues (e j) := fun j => by
    change singularValue (matToCLM S) j.1 = _
    rw [hlt j.1 j.2, Real.sqrt_sq (hnn (e j))]
  have hanti : Antitone (hSh.eigenvalues ∘ e) := fun a b hab => by
    change hSh.eigenvalues (e b) ≤ hSh.eigenvalues (e a)
    rw [← hsqrt a, ← hsqrt b]
    exact antitone_matrixSingularValue S hab
  let e₀ : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hanti₀ : Antitone (hSh.eigenvalues ∘ e₀) := fun a b hab => by
    have ha : hSh.eigenvalues (e₀ a) = hSh.eigenvalues₀ a := by simp [Matrix.IsHermitian.eigenvalues, e₀]
    have hb : hSh.eigenvalues (e₀ b) = hSh.eigenvalues₀ b := by simp [Matrix.IsHermitian.eigenvalues, e₀]
    change hSh.eigenvalues (e₀ b) ≤ hSh.eigenvalues (e₀ a)
    rw [ha, hb]; exact hSh.eigenvalues₀_antitone hab
  rw [hsqrt k, antitone_comp_equiv_eq hSh.eigenvalues e e₀ hanti hanti₀ k]
  simp [Matrix.IsHermitian.eigenvalues, e₀]

/-- For PSD `S`, the sorted eigenvalues of `S * S` are `(λ_j(S)) ^ 2`. -/
theorem eigenvalues₀_sq_of_posSemidef {S : Matrix n n ℂ} (hS : S.PosSemidef)
    (hS2 : (S * S).IsHermitian) (j : Fin (Fintype.card n)) :
    hS2.eigenvalues₀ j = hS.isHermitian.eigenvalues₀ j ^ 2 := by
  have hSh : S.IsHermitian := hS.isHermitian
  have hnn : ∀ i : n, 0 ≤ hSh.eigenvalues i := hSh.posSemidef_iff_eigenvalues_nonneg.mp hS
  have hS2_psd : (S * S).PosSemidef := by
    have : S * S = Sᴴ * S := by rw [hSh.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self S
  have heig : ∀ i : n, ((matToCLM (S * S))† ∘L matToCLM (S * S)) (hSh.eigenvectorBasis i) =
      (((hSh.eigenvalues i ^ 2) ^ 2 : ℝ) : ℂ) • hSh.eigenvectorBasis i := fun i => by
    rw [← matToCLM_conjTranspose, ← matToCLM_mul, hS2.eq]
    have hS2v : (S * S) *ᵥ (hSh.eigenvectorBasis i).ofLp =
        ((hSh.eigenvalues i ^ 2 : ℝ) : ℂ) • (hSh.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hSh.mulVec_eigenvectorBasis i, Matrix.mulVec_smul,
        hSh.mulVec_eigenvectorBasis i, smul_smul]
      ext a
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    ext a
    rw [matToCLM_apply, ← Matrix.mulVec_mulVec, hS2v, Matrix.mulVec_smul, hS2v, smul_smul]
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  obtain ⟨e, _, hlt, _⟩ := exists_equiv_singularValue_eq_sqrt_of_eigenbasis
    (matToCLM (S * S)) hSh.eigenvectorBasis (fun i => (hSh.eigenvalues i ^ 2) ^ 2)
    (fun _ => sq_nonneg _) heig
  have hsqrt : ∀ k : Fin (Fintype.card n),
      matrixSingularValue (S * S) k.1 = hSh.eigenvalues (e k) ^ 2 := fun k => by
    change singularValue (matToCLM (S * S)) k.1 = _
    rw [hlt k.1 k.2, Real.sqrt_sq (sq_nonneg _)]
  have hanti : Antitone ((fun i => hSh.eigenvalues i ^ 2) ∘ e) := fun a b hab => by
    change hSh.eigenvalues (e b) ^ 2 ≤ hSh.eigenvalues (e a) ^ 2
    rw [← hsqrt a, ← hsqrt b]; exact antitone_matrixSingularValue (S * S) hab
  let e₀ : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hanti₀ : Antitone ((fun i => hSh.eigenvalues i ^ 2) ∘ e₀) := fun a b hab => by
    have ha : hSh.eigenvalues (e₀ a) = hSh.eigenvalues₀ a := by simp [Matrix.IsHermitian.eigenvalues, e₀]
    have hb : hSh.eigenvalues (e₀ b) = hSh.eigenvalues₀ b := by simp [Matrix.IsHermitian.eigenvalues, e₀]
    change hSh.eigenvalues (e₀ b) ^ 2 ≤ hSh.eigenvalues (e₀ a) ^ 2
    rw [ha, hb]
    exact pow_le_pow_left₀ (by rw [← hb]; exact hnn _) (hSh.eigenvalues₀_antitone hab) 2
  have hsv := matrixSingularValue_eq_eigenvalues₀_of_posSemidef hS2_psd j
  have heq : hS2.eigenvalues₀ j = hS2_psd.isHermitian.eigenvalues₀ j := rfl
  rw [heq, ← hsv, hsqrt j, antitone_comp_equiv_eq (fun i => hSh.eigenvalues i ^ 2) e e₀ hanti hanti₀ j]
  simp [Matrix.IsHermitian.eigenvalues, e₀]

/-- **Finite-Dimensional Courant–Fischer Upper Bound:**
If `A : Matrix n n ℂ` is Hermitian, `j : Fin (Fintype.card n)`, and `V : Submodule ℂ (n → ℂ)` has
`Fintype.card n - j.1 ≤ Module.finrank ℂ V` with `Re ⟨x, A x⟩ ≤ c ‖x‖²` for all `x ∈ V`,
then `hA.eigenvalues₀ j ≤ c`. -/
theorem eigenvalues₀_le_of_subspace {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card n)) {c : ℝ} (V : Submodule ℂ (n → ℂ))
    (hdim : Fintype.card n - j.1 ≤ Module.finrank ℂ V)
    (hquad : ∀ x ∈ V, (star x ⬝ᵥ (A *ᵥ x)).re ≤ c * (star x ⬝ᵥ x).re) :
    hA.eigenvalues₀ j ≤ c := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : ∀ k : Fin (Fintype.card n), hA.eigenvalues (e k) = hA.eigenvalues₀ k := fun k => by
    simp [Matrix.IsHermitian.eigenvalues, e]
  let u : Fin (j.1 + 1) → (n → ℂ) := fun r => (hA.eigenvectorBasis (e ⟨r.1, by omega⟩)).ofLp
  let W : Submodule ℂ (n → ℂ) := Submodule.span ℂ (Set.range u)
  have hu_orth : ∀ a b : Fin (j.1 + 1), star (u a) ⬝ᵥ u b = if a = b then 1 else 0 := by
    intro a b
    have h1 : ⟪hA.eigenvectorBasis (e ⟨a.1, by omega⟩), hA.eigenvectorBasis (e ⟨b.1, by omega⟩)⟫_ℂ =
        if a = b then 1 else 0 := by
      rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : e ⟨a.1, by omega⟩ ≠ e ⟨b.1, by omega⟩ := fun h => by
          have hval : (⟨a.1, by omega⟩ : Fin (Fintype.card n)).1 =
              (⟨b.1, by omega⟩ : Fin (Fintype.card n)).1 := congrArg Fin.val (e.injective h)
          exact hab (Fin.ext hval)
        simp [hab, hne]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [u, dotProduct, mul_comm] using h1
  have hu_li : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum r
    have hdot := congrArg (fun v : n → ℂ => star (u r) ⬝ᵥ v) hsum
    simp only [dotProduct_zero, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
    rw [Finset.sum_eq_single r] at hdot
    · rw [hu_orth r r, ite_eq_left rfl, mul_one] at hdot; exact hdot
    · intro b _ hbr; rw [hu_orth r b, ite_eq_right hbr.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hdimW : Module.finrank ℂ W = j.1 + 1 := by
    rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hdim_sup : Module.finrank ℂ (W ⊔ V : Submodule ℂ (n → ℂ)) ≤ Fintype.card n := by
    calc Module.finrank ℂ (W ⊔ V : Submodule ℂ (n → ℂ))
        ≤ Module.finrank ℂ (n → ℂ) := Submodule.finrank_le _
      _ = Fintype.card n := Module.finrank_pi ℂ
  have hdim_inf : 1 ≤ Module.finrank ℂ (W ⊓ V : Submodule ℂ (n → ℂ)) := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W V
    omega
  have hne_bot : (W ⊓ V : Submodule ℂ (n → ℂ)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim_inf; omega
  obtain ⟨x, hxWV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨hxW, hxV⟩ := Submodule.mem_inf.mp hxWV
  obtain ⟨α, hα⟩ : ∃ α : Fin (j.1 + 1) → ℂ, ∑ r : Fin (j.1 + 1), α r • u r = x := by
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxW
    exact ⟨fun r => f r, by simpa [Finsupp.sum_fintype] using hf⟩
  have hAu : ∀ r : Fin (j.1 + 1), A *ᵥ u r = (hA.eigenvalues₀ ⟨r.1, by omega⟩ : ℂ) • u r := fun r => by
    rw [← hev ⟨r.1, by omega⟩]; exact hA.mulVec_eigenvectorBasis (e ⟨r.1, by omega⟩)
  have hnorm_x : (star x ⬝ᵥ x).re = ∑ r : Fin (j.1 + 1), ‖α r‖ ^ 2 := by
    rw [← hα]
    have hdot : star (∑ r : Fin (j.1 + 1), α r • u r) ⬝ᵥ (∑ r : Fin (j.1 + 1), α r • u r) =
        ∑ r : Fin (j.1 + 1), ((‖α r‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single r]
      · rw [star_smul, smul_dotProduct, dotProduct_smul, hu_orth r r, ite_eq_left rfl,
          smul_eq_mul, smul_eq_mul, mul_one, RCLike.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow]
      · intro b _ hbr
        rw [star_smul, smul_dotProduct, dotProduct_smul, hu_orth r b, ite_eq_right hbr.symm]; simp
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => Complex.ofReal_re _
  have hnorm_pos : 0 < (star x ⬝ᵥ x).re := by
    have hnn : 0 ≤ (star x ⬝ᵥ x).re := by rw [hnorm_x]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => hx0 ?_
    have hsum0 : ∑ r : Fin (j.1 + 1), ‖α r‖ ^ 2 = 0 := by linarith
    have hall0 : ∀ r : Fin (j.1 + 1), α r = 0 := fun r => by
      have hr : ‖α r‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (Finset.mem_univ r)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr)
    rw [← hα]; exact Finset.sum_eq_zero fun r _ => by rw [hall0 r, zero_smul]
  have hAx : (star x ⬝ᵥ (A *ᵥ x)).re =
      ∑ r : Fin (j.1 + 1), hA.eigenvalues₀ ⟨r.1, by omega⟩ * ‖α r‖ ^ 2 := by
    rw [← hα]
    have hmul : A *ᵥ (∑ r : Fin (j.1 + 1), α r • u r) =
        ∑ r : Fin (j.1 + 1), (α r * (hA.eigenvalues₀ ⟨r.1, by omega⟩ : ℂ)) • u r := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_smul, hAu r, smul_smul]
    rw [hmul]
    have hdot : star (∑ r : Fin (j.1 + 1), α r • u r) ⬝ᵥ
          (∑ r : Fin (j.1 + 1), (α r * (hA.eigenvalues₀ ⟨r.1, by omega⟩ : ℂ)) • u r) =
        ∑ r : Fin (j.1 + 1), ((hA.eigenvalues₀ ⟨r.1, by omega⟩ * ‖α r‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single r]
      · rw [star_smul, smul_dotProduct, dotProduct_smul, hu_orth r r, ite_eq_left rfl,
          smul_eq_mul, smul_eq_mul, mul_one, RCLike.star_def]
        have h1 : starRingEnd ℂ (α r) * (α r * (hA.eigenvalues₀ ⟨r.1, by omega⟩ : ℂ)) =
            (hA.eigenvalues₀ ⟨r.1, by omega⟩ : ℂ) * (starRingEnd ℂ (α r) * α r) := by ring
        rw [h1, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      · intro b _ hbr
        rw [star_smul, smul_dotProduct, dotProduct_smul, hu_orth r b, ite_eq_right hbr.symm]; simp
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => Complex.ofReal_re _
  have hlb : hA.eigenvalues₀ j * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
    rw [hnorm_x, hAx, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hrj : (⟨r.1, by omega⟩ : Fin (Fintype.card n)) ≤ j :=
      Fin.le_def.mpr (Nat.lt_succ_iff.mp r.2)
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hrj) (sq_nonneg _)
  have hub := hquad x hxV
  nlinarith

/-- **Theorem 1 :**
For Hermitian `R` (`S = R²`), contraction `T` (`1 - Tᴴ T ≥ 0`), `W = R T R`, `P = Wᴴ W`,
and `M = 2 P - S²`, every `j : Fin (Fintype.card n)` satisfies `λ_j(2 P - S²) ≤ λ_j(S²)`. -/
theorem mirror_eigenvalues₀_le {R T : Matrix n n ℂ}
    (hR : R.IsHermitian) (hT : (1 - Tᴴ * T).PosSemidef)
    (hM : ((2 : ℂ) • ((R * T * R)ᴴ * (R * T * R)) - (R * R) * (R * R)).IsHermitian)
    (hS2 : ((R * R) * (R * R)).IsHermitian) (j : Fin (Fintype.card n)) :
    hM.eigenvalues₀ j ≤ hS2.eigenvalues₀ j := by
  set S := R * R
  have hS_psd : S.PosSemidef := by
    have : S = Rᴴ * R := by rw [hR.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have hSh : S.IsHermitian := hS_psd.isHermitian
  rw [eigenvalues₀_sq_of_posSemidef hS_psd hS2 j]
  set sj : ℝ := hSh.eigenvalues₀ j
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : ∀ i : n, hSh.eigenvalues i = hSh.eigenvalues₀ (e.symm i) := fun i => by
    have h1 : hSh.eigenvalues (e (e.symm i)) = hSh.eigenvalues₀ (e.symm i) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    simpa using h1
  have hsj_nn : 0 ≤ sj := by
    change 0 ≤ hSh.eigenvalues₀ j
    rw [← Equiv.symm_apply_apply e j, ← hev (e j)]
    exact hSh.posSemidef_iff_eigenvalues_nonneg.mp hS_psd (e j)
  set U : Matrix n n ℂ := (hSh.eigenvectorUnitary : Matrix n n ℂ)
  let dE : n → ℂ := fun i => if (e.symm i).1 < j.1 then 0 else 1
  let E : Matrix n n ℂ := U * Matrix.diagonal dE * star U
  have hEh : E.IsHermitian := by
    dsimp only [E]
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hdE : star dE = dE := by
      funext i; simp only [Pi.star_apply, dE]; split_ifs <;> simp
    rw [hdE, Matrix.mul_assoc]
  have hS_spec : S = U * Matrix.diagonal (RCLike.ofReal ∘ hSh.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hSh.spectral_theorem
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hSh.eigenvectorUnitary.2
  have hU_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hSh.eigenvectorUnitary.2
  have hE_sub : (E * ((sj : ℂ) • (1 : Matrix n n ℂ) - S) * E).PosSemidef := by
    have h1_eq : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * star U := by
      rw [Matrix.mul_one, hUU]
    have hmid : (sj : ℂ) • (1 : Matrix n n ℂ) - S =
        U * Matrix.diagonal (fun i => ((sj - hSh.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [h1_eq, hS_spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp
    have hprod : E * ((sj : ℂ) • (1 : Matrix n n ℂ) - S) * E =
        (star U)ᴴ * Matrix.diagonal (fun i =>
          if (e.symm i).1 < j.1 then (0 : ℂ) else ((sj - hSh.eigenvalues i : ℝ) : ℂ)) * star U := by
      rw [hmid]
      dsimp only [E]
      have hassoc : U * Matrix.diagonal dE * star U *
            (U * Matrix.diagonal (fun i => ((sj - hSh.eigenvalues i : ℝ) : ℂ)) * star U) *
            (U * Matrix.diagonal dE * star U) =
          U * (Matrix.diagonal dE * (star U * U) *
            Matrix.diagonal (fun i => ((sj - hSh.eigenvalues i : ℝ) : ℂ)) * (star U * U) *
            Matrix.diagonal dE) * star U := by simp only [Matrix.mul_assoc]
      rw [hassoc, hU_mul, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      congr 2; ext a b
      simp only [Matrix.diagonal_apply, dE]
      split_ifs <;> simp
    rw [hprod]
    have hD_psd : (Matrix.diagonal (fun i =>
        if (e.symm i).1 < j.1 then (0 : ℂ) else ((sj - hSh.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      have hfac : Matrix.diagonal (fun i =>
          if (e.symm i).1 < j.1 then (0 : ℂ) else ((sj - hSh.eigenvalues i : ℝ) : ℂ)) =
          (Matrix.diagonal (fun i =>
            if (e.symm i).1 < j.1 then (0 : ℂ) else (Real.sqrt (sj - hSh.eigenvalues i) : ℂ)))ᴴ *
          Matrix.diagonal (fun i =>
            if (e.symm i).1 < j.1 then (0 : ℂ) else (Real.sqrt (sj - hSh.eigenvalues i) : ℂ)) := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hi : (e.symm i).1 < j.1
        · simp [hi]
        · have hge : j ≤ e.symm i := Fin.le_def.mpr (Nat.le_of_not_lt hi)
          have hdiff_nn : 0 ≤ sj - hSh.eigenvalues i := by
            rw [hev i]; exact sub_nonneg.mpr (hSh.eigenvalues₀_antitone hge)
          simp only [hi, ↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Real.mul_self_sqrt hdiff_nn]
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    exact hD_psd.conjTranspose_mul_mul_same (star U)
  let A_ker : Matrix n n ℂ := (1 - E) * T * R
  let V : Submodule ℂ (n → ℂ) := LinearMap.ker A_ker.mulVecLin
  have h1E_rank : Module.finrank ℂ (LinearMap.range (1 - E).mulVecLin) ≤ j.1 := by
    let cols : Fin j.1 → (n → ℂ) := fun r => U.col (e ⟨r.1, lt_trans r.2 j.2⟩)
    have hsub : LinearMap.range (1 - E).mulVecLin ≤ Submodule.span ℂ (Set.range cols) := by
      rintro _ ⟨v, rfl⟩
      have h1E : (1 : Matrix n n ℂ) - E =
          U * Matrix.diagonal (fun i => if (e.symm i).1 < j.1 then (1 : ℂ) else 0) * star U := by
        have h1_eq : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * star U := by
          rw [Matrix.mul_one, hUU]
        conv_lhs => rw [h1_eq]
        dsimp only [E]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext a b
        simp [Matrix.diagonal_apply, Matrix.one_apply, dE]
        split_ifs <;> simp
      change (1 - E) *ᵥ v ∈ _
      rw [h1E, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      set w := star U *ᵥ v
      have hexp : U *ᵥ (Matrix.diagonal (fun i => if (e.symm i).1 < j.1 then (1 : ℂ) else 0) *ᵥ w) =
          ∑ r : Fin j.1, w (e ⟨r.1, lt_trans r.2 j.2⟩) • cols r := by
        ext a
        rw [Matrix.mulVec, dotProduct]
        simp_rw [Matrix.mulVec_diagonal]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Matrix.col_apply]
        rw [← e.sum_comp]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (Fintype.card n) => k.1 < j.1)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card n) => ¬ k.1 < j.1),
            U a (e k) * ((if (e.symm (e k)).1 < j.1 then (1 : ℂ) else 0) * w (e k)) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnk : ¬ k.1 < j.1 := (Finset.mem_filter.mp hk).2
            simp [hnk]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin j.1 → ℕ) h))
          (fun r _ => ⟨⟨r.1, lt_trans r.2 j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
          (fun k hk => by
            have hklt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
            simp [hklt, mul_comm])
      rw [hexp]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    calc Module.finrank ℂ (LinearMap.range (1 - E).mulVecLin)
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range cols)) := Submodule.finrank_mono hsub
      _ ≤ (Set.range cols).toFinset.card := finrank_span_le_card (Set.range cols)
      _ = (Finset.univ.image cols).card := by congr 1; ext v; simp
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = j.1 := by simp
  have hdimV : Fintype.card n - j.1 ≤ Module.finrank ℂ V := by
    have hrange_le : LinearMap.range A_ker.mulVecLin ≤ LinearMap.range (1 - E).mulVecLin := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(T * R) *ᵥ x, ?_⟩
      change (1 - E) *ᵥ ((T * R) *ᵥ x) = ((1 - E) * T * R) *ᵥ x
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hrk := LinearMap.finrank_range_add_finrank_ker A_ker.mulVecLin
    have hcard : Module.finrank ℂ (n → ℂ) = Fintype.card n := Module.finrank_pi ℂ
    have hrle : Module.finrank ℂ (LinearMap.range A_ker.mulVecLin) ≤ j.1 :=
      (Submodule.finrank_mono hrange_le).trans h1E_rank
    change Fintype.card n - j.1 ≤ Module.finrank ℂ (LinearMap.ker A_ker.mulVecLin)
    omega
  refine eigenvalues₀_le_of_subspace hM j V hdimV fun x hx => ?_
  have hx0 : ((1 - E) * T * R) *ᵥ x = 0 := hx
  have hEx : E *ᵥ (T *ᵥ (R *ᵥ x)) = T *ᵥ (R *ᵥ x) := by
    have h1 : (1 - E) *ᵥ (T *ᵥ (R *ᵥ x)) = 0 := by
      simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hx0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    exact h1.symm
  exact MatrixInequalities.mirror_subspace_quadratic_bound hR hT hEh hsj_nn hE_sub x hEx

end CourantFischerAndMirror

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `mirror_eigenvalues₀_le` on a non-commuting `2×2` Hermitian `R`
and Pauli contraction `T = !![0, 1; 1, 0]`. -/
example :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℂ := R * R
    let W : Matrix (Fin 2) (Fin 2) ℂ := R * T * R
    let M : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • (Wᴴ * W) - S * S
    R * T ≠ T * R ∧
      ∃ (hM : M.IsHermitian) (hS2 : (S * S).IsHermitian),
        ∀ j : Fin (Fintype.card (Fin 2)), hM.eigenvalues₀ j ≤ hS2.eigenvalues₀ j := by
  intro R T S W M
  have hR : R.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]
  have hT : (1 - Tᴴ * T).PosSemidef := by
    have h0 : 1 - Tᴴ * T = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [h0]; exact Matrix.PosSemidef.zero
  have hS : S.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hR.eq]
  have hS2 : (S * S).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS.eq]
  have hM : M.IsHermitian := by
    dsimp only [M]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS2.eq]
    simp
  refine ⟨?_, hM, hS2, fun j => mirror_eigenvalues₀_le hR hT hM hS2 j⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [R, T, Matrix.mul_apply, Fin.sum_univ_two] at h01

end MatrixInequalities.LibF
