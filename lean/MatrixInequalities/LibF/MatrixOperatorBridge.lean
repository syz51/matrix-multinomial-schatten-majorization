/-
Foundations of `LibF` (`matrix-inequalities`):
Finite-Dimensional Matrix-to-Operator Bridge & Master Eigenbasis Singular-Value Formula.

Bridges `Matrix m n ℂ` to `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m` (`matToCLM`, `clmToMat`)
with full algebraic, adjoint, positivity, trace, Hilbert–Schmidt, and unitary-isometry
compatibility, and proves the master finite-dimensional eigenbasis singular-value formula:
any orthonormal eigenbasis of `T† ∘L T` determines `singularValue T` up to sorting and yields
`schattenNorm p T ^ p = ∑ i, Real.sqrt (μ i) ^ p` for all `p > 0`.
-/
import MatrixInequalities.LibOp.TraceClass
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section MatrixCLMBridge

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- Continuous linear operator `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m` induced by
a complex matrix `A : Matrix m n ℂ` via `Matrix.toEuclideanLin`. -/
noncomputable def matToCLM [DecidableEq n] (A : Matrix m n ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Inverse map recovering the complex matrix of a continuous linear map between
complex Euclidean spaces. -/
noncomputable def clmToMat [DecidableEq n] (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m) :
    Matrix m n ℂ :=
  Matrix.toEuclideanLin.symm T.toLinearMap

@[simp]
theorem matToCLM_apply [DecidableEq n] (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (i : m) :
    (matToCLM A x).ofLp i = (A *ᵥ x.ofLp) i := by
  change ((Matrix.toEuclideanLin A) x).ofLp i = _
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]

@[simp]
theorem clmToMat_matToCLM [DecidableEq n] (A : Matrix m n ℂ) :
    clmToMat (matToCLM A) = A := by
  simp [clmToMat, matToCLM]

@[simp]
theorem matToCLM_clmToMat [DecidableEq n] (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m) :
    matToCLM (clmToMat T) = T := by
  ext x i
  change ((Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T.toLinearMap)) x).ofLp i = _
  simp

theorem matToCLM_injective [DecidableEq n] :
    Function.Injective (matToCLM (m := m) (n := n)) :=
  Function.LeftInverse.injective clmToMat_matToCLM

@[simp]
theorem matToCLM_zero [DecidableEq n] : matToCLM (0 : Matrix m n ℂ) = 0 := by
  ext x i; simp

@[simp]
theorem matToCLM_one [DecidableEq n] :
    matToCLM (1 : Matrix n n ℂ) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ n) := by
  ext x i; simp

@[simp]
theorem matToCLM_add [DecidableEq n] (A B : Matrix m n ℂ) :
    matToCLM (A + B) = matToCLM A + matToCLM B := by
  ext x i; simp [Matrix.add_mulVec]

@[simp]
theorem matToCLM_sub [DecidableEq n] (A B : Matrix m n ℂ) :
    matToCLM (A - B) = matToCLM A - matToCLM B := by
  ext x i; simp [Matrix.sub_mulVec]

@[simp]
theorem matToCLM_neg [DecidableEq n] (A : Matrix m n ℂ) :
    matToCLM (-A) = -matToCLM A := by
  ext x i; simp [Matrix.neg_mulVec]

@[simp]
theorem matToCLM_smul [DecidableEq n] (c : ℂ) (A : Matrix m n ℂ) :
    matToCLM (c • A) = c • matToCLM A := by
  ext x i; simp [Matrix.smul_mulVec]

@[simp]
theorem matToCLM_mul [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    matToCLM (A * B) = matToCLM A ∘L matToCLM B := by
  ext x i
  simp only [matToCLM_apply]
  rw [← Matrix.mulVec_mulVec]
  exact congrFun (congrArg (A *ᵥ ·) (funext fun j => (matToCLM_apply B x j).symm)) i

@[simp]
theorem matToCLM_pow [DecidableEq n] (A : Matrix n n ℂ) (k : ℕ) :
    matToCLM (A ^ k) = (matToCLM A) ^ k := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ, pow_succ, matToCLM_mul, ih]
    rfl

/-- Adjoint compatibility: `(matToCLM A)† = matToCLM Aᴴ`. -/
@[simp]
theorem matToCLM_conjTranspose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    matToCLM Aᴴ = (matToCLM A)† := by
  refine ContinuousLinearMap.ext fun y => ext_inner_right ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    matToCLM_apply, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem matToCLM_isSymmetric_iff [DecidableEq n] (A : Matrix n n ℂ) :
    (matToCLM A).IsSymmetric ↔ A.IsHermitian := by
  constructor
  · intro hSym
    have hadj : (matToCLM A)† = matToCLM A := by
      refine ContinuousLinearMap.ext fun y => ext_inner_right ℂ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (hSym y x).symm
    rw [← matToCLM_conjTranspose] at hadj
    exact matToCLM_injective hadj
  · intro hH x y
    have hadj : (matToCLM A)† = matToCLM A := by
      rw [← matToCLM_conjTranspose, hH.eq]
    change ⟪matToCLM A x, y⟫_ℂ = ⟪x, matToCLM A y⟫_ℂ
    rw [← hadj, ContinuousLinearMap.adjoint_inner_left, hadj]

theorem matToCLM_isPositive_iff [DecidableEq n] (A : Matrix n n ℂ) :
    (matToCLM A).IsPositive ↔ A.PosSemidef := by
  constructor
  · intro hP
    have hH : A.IsHermitian := (matToCLM_isSymmetric_iff A).mp hP.isSymmetric
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
    have hre : 0 ≤ (⟪matToCLM A v, v⟫_ℂ).re := hP.re_inner_nonneg_left v
    have hsym : ⟪matToCLM A v, v⟫_ℂ = ⟪v, matToCLM A v⟫_ℂ := hP.isSymmetric v v
    have him : (⟪matToCLM A v, v⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪matToCLM A v, v⟫_ℂ = ⟪matToCLM A v, v⟫_ℂ := by
        rw [inner_conj_symm]
        exact hsym.symm
      exact Complex.conj_eq_iff_im.mp hconj
    have hdot : star x ⬝ᵥ (A *ᵥ x) = ⟪matToCLM A v, v⟫_ℂ := by
      rw [hsym, EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct, mul_comm]
    rw [hdot, Complex.le_def]
    exact ⟨hre, him.symm⟩
  · intro hPSD
    have hSym : (matToCLM A).IsSymmetric := (matToCLM_isSymmetric_iff A).mpr hPSD.isHermitian
    refine ⟨hSym, fun v => ?_⟩
    change 0 ≤ (⟪matToCLM A v, v⟫_ℂ).re
    have hsym : ⟪matToCLM A v, v⟫_ℂ = ⟪v, matToCLM A v⟫_ℂ := hSym v v
    have hdot : ⟪matToCLM A v, v⟫_ℂ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
      rw [hsym, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hdot]
    exact (Complex.le_def.mp (hPSD.dotProduct_mulVec_nonneg v.ofLp)).1

/-- Every `matToCLM A` has rank `≤ Fintype.card n` and `≤ Fintype.card m`. -/
theorem hasRankLe_matToCLM_right [DecidableEq n] (A : Matrix m n ℂ) :
    HasRankLe (matToCLM A) (Fintype.card n) := by
  refine ⟨inferInstance, ?_⟩
  calc Module.finrank ℂ (LinearMap.range (matToCLM A).toLinearMap)
      ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := LinearMap.finrank_range_le _
    _ = Fintype.card n := finrank_euclideanSpace

theorem hasRankLe_matToCLM_left [DecidableEq n] (A : Matrix m n ℂ) :
    HasRankLe (matToCLM A) (Fintype.card m) := by
  refine ⟨inferInstance, ?_⟩
  calc Module.finrank ℂ (LinearMap.range (matToCLM A).toLinearMap)
      ≤ Module.finrank ℂ (EuclideanSpace ℂ m) := Submodule.finrank_le _
    _ = Fintype.card m := finrank_euclideanSpace

theorem isCompactOperator_matToCLM [DecidableEq n] (A : Matrix m n ℂ) :
    IsCompactOperator (matToCLM A) :=
  (hasRankLe_matToCLM_right A).isCompactOperator

theorem isSchatten_matToCLM [DecidableEq n] (A : Matrix m n ℂ) {p : ℝ} (hp : 0 < p) :
    IsSchatten p (matToCLM A) :=
  (hasRankLe_matToCLM_right A).isSchatten hp

theorem isTraceClass_matToCLM [DecidableEq n] (A : Matrix n n ℂ) :
    IsTraceClass (matToCLM A) :=
  isSchatten_matToCLM A zero_lt_one

/-- Exact trace coincidence: `LibOp.opTrace (matToCLM A) = A.trace`. -/
theorem opTrace_matToCLM [DecidableEq n] (A : Matrix n n ℂ) :
    opTrace (matToCLM A) = A.trace := by
  rw [opTrace_eq_sum_orthonormalBasis (EuclideanSpace.basisFun n ℂ) (matToCLM A)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Matrix.mulVec, EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- Exact Hilbert–Schmidt / Frobenius norm-squared coincidence:
`LibOp.hsNorm (matToCLM A) ^ 2 = (Aᴴ * A).trace.re`. -/
theorem hsNorm_sq_matToCLM [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    hsNorm (matToCLM A) ^ 2 = ((Aᴴ * A).trace).re := by
  rw [hsNorm_sq_eq_sum_orthonormalBasis (EuclideanSpace.basisFun n ℂ) (matToCLM A)]
  have htr : (Aᴴ * A).trace = ∑ j : n, ∑ i : m, starRingEnd ℂ (A i j) * A i j := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul : (starRingEnd ℂ (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hmul]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]

/-- Linear isometry equivalence on `EuclideanSpace ℂ n` induced by a unitary matrix
`U ∈ Matrix.unitaryGroup n ℂ`. -/
noncomputable def unitaryToLinearIsometryEquiv [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (matToCLM (U : Matrix n n ℂ)).toLinearMap
    (matToCLM (star (U : Matrix n n ℂ))).toLinearMap
    (by
      ext x i
      change ((matToCLM (U : Matrix n n ℂ) ∘L matToCLM (star (U : Matrix n n ℂ))) x).ofLp i = x.ofLp i
      rw [← matToCLM_mul, Unitary.mul_star_self_of_mem U.2, matToCLM_one]; rfl)
    (by
      ext x i
      change ((matToCLM (star (U : Matrix n n ℂ)) ∘L matToCLM (U : Matrix n n ℂ)) x).ofLp i = x.ofLp i
      rw [← matToCLM_mul, Unitary.star_mul_self_of_mem U.2, matToCLM_one]; rfl)
  norm_map' x := by
    change ‖matToCLM (U : Matrix n n ℂ) x‖ = ‖x‖
    have hsq : ‖matToCLM (U : Matrix n n ℂ) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left,
        ← matToCLM_conjTranspose, ← matToCLM_mul]
      have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
        Unitary.star_mul_self_of_mem U.2
      rw [hUU, matToCLM_one]
      simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) x)
    nlinarith [norm_nonneg (matToCLM (U : Matrix n n ℂ) x), norm_nonneg x]

@[simp]
theorem unitaryToLinearIsometryEquiv_apply [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    unitaryToLinearIsometryEquiv U x = matToCLM (U : Matrix n n ℂ) x := rfl

end MatrixCLMBridge

/-! ## Master Orthonormal-Eigenbasis Formula for Singular Values & Schatten Norms -/

section EigenbasisSpectralFormula

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Master Finite-Dimensional Spectral Formula:**
If `b : OrthonormalBasis ι ℂ H₁` diagonalizes `T† ∘L T` with nonnegative eigenvalues `μ : ι → ℝ`,
then there is a permutation `e : Fin (Fintype.card ι) ≃ ι` such that `μ ∘ e` is antitone,
`singularValue T k = Real.sqrt (μ (e ⟨k, hk⟩))` for `k < Fintype.card ι`, and
`singularValue T k = 0` for `k ≥ Fintype.card ι`. -/
theorem exists_equiv_singularValue_eq_sqrt_of_eigenbasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : H₁ →L[ℂ] H₂) (b : OrthonormalBasis ι ℂ H₁) (μ : ι → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (heig : ∀ i, (T† ∘L T) (b i) = (μ i : ℂ) • b i) :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      Antitone (fun k => μ (e k)) ∧
      (∀ (k : ℕ) (hk : k < Fintype.card ι), singularValue T k = Real.sqrt (μ (e ⟨k, hk⟩))) ∧
      (∀ k : ℕ, Fintype.card ι ≤ k → singularValue T k = 0) := by
  let d := Fintype.card ι
  let e₀ : Fin d ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin d → ℝ := fun k => -μ (e₀ k)
  let perm : Equiv.Perm (Fin d) := Tuple.sort f
  let e : Fin d ≃ ι := perm.trans e₀
  have hanti : Antitone (fun k : Fin d => μ (e k)) := by
    intro a b hab
    have hmon : f (perm a) ≤ f (perm b) := Tuple.monotone_sort f hab
    dsimp only [f, e, Equiv.trans_apply] at hmon ⊢
    linarith
  have hrank : HasRankLe T d := by
    have : FiniteDimensional ℂ H₁ := Module.Finite.of_basis b.toBasis
    refine ⟨inferInstance, (LinearMap.finrank_range_le _).trans ?_⟩
    rw [Module.finrank_eq_card_basis b.toBasis]
  have hK : IsCompactOperator T := hrank.isCompactOperator
  let σ : ℕ → ℝ := fun k => if hk : k < d then Real.sqrt (μ (e ⟨k, hk⟩)) else 0
  let u : ℕ → H₁ := fun k => if hk : k < d then b (e ⟨k, hk⟩) else 0
  let v : ℕ → H₂ := fun k => if σ k = 0 then 0 else ((σ k : ℂ)⁻¹) • T (u k)
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k => by
    dsimp only [σ]; split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hσ_anti : Antitone σ := fun a b hab => by
    dsimp only [σ]
    split_ifs with hb ha ha
    · exact Real.sqrt_le_sqrt (hanti (Fin.mk_le_mk.mpr hab))
    · omega
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hnorm_Tu : ∀ (k : ℕ) (hk : k < d), ‖T (u k)‖ = σ k := fun k hk => by
    have hsq : ‖T (u k)‖ ^ 2 = σ k ^ 2 := by
      simp only [u, σ, dite_eq_left hk]
      rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, heig,
        inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, b.orthonormal.1,
        Real.sq_sqrt (hμ_nn _)]
      simp
    nlinarith [norm_nonneg (T (u k)), hσ_nn k]
  have hu_orth : Orthonormal ℂ (fun k : {k : ℕ // σ k ≠ 0} => u k.1) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 < d := by by_contra h; exact i.2 (by simp [σ, h])
    have hj : j.1 < d := by by_contra h; exact j.2 (by simp [σ, h])
    simp only [u, dite_eq_left hi, dite_eq_left hj]
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e ⟨i.1, hi⟩ ≠ e ⟨j.1, hj⟩ := fun h =>
        hij (Subtype.ext (congrArg Fin.val (e.injective h)))
      simp [hij, hne]
  have hv_orth : Orthonormal ℂ (fun k : {k : ℕ // σ k ≠ 0} => v k.1) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 < d := by by_contra h; exact i.2 (by simp [σ, h])
    have hj : j.1 < d := by by_contra h; exact j.2 (by simp [σ, h])
    simp only [v, ite_eq_right i.2, ite_eq_right j.2, inner_smul_left, inner_smul_right]
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ((σ j.1 : ℂ)⁻¹) * (starRingEnd ℂ ((σ i.1 : ℂ)⁻¹) * ⟪(T† ∘L T) (u i.1), u j.1⟫_ℂ) = _
    simp only [u, dite_eq_left hi, dite_eq_left hj, heig, inner_smul_left]
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one, Complex.conj_ofReal]
      have hsq : (σ i.1 : ℂ) * (σ i.1 : ℂ) = (μ (e ⟨i.1, hi⟩) : ℂ) := by
        simp only [σ, dite_eq_left hi, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_nn _)]
      have hne : (σ i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.2
      rw [map_inv₀, Complex.conj_ofReal, ← hsq]
      field_simp [hne]
    · have hne : e ⟨i.1, hi⟩ ≠ e ⟨j.1, hj⟩ := fun h =>
        hij (Subtype.ext (congrArg Fin.val (e.injective h)))
      simp [hij, hne]
  have hact : ∀ k, T (u k) = (σ k : ℂ) • v k := fun k => by
    by_cases hk : k < d
    · by_cases hs : σ k = 0
      · have h0 : T (u k) = 0 := norm_eq_zero.mp (by rw [hnorm_Tu k hk, hs])
        rw [h0, hs]; simp
      · simp only [v, ite_eq_right hs, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_smul]
    · simp [u, σ, hk]
  have herr : ∀ N, ‖T - ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v i) (u i)‖ ≤ σ N := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (hσ_nn N) fun x => ?_
    have hrexp : x = ∑ j : Fin d, ⟪b (e j), x⟫_ℂ • b (e j) := by
      have h1 := (b.sum_repr' x).symm
      rw [← e.sum_comp] at h1
      exact h1
    have hdiff : (T - ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v i) (u i)) x =
        ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
          ⟪b (e j), x⟫_ℂ • T (b (e j)) := by
      have hTx : T x = ∑ j : Fin d, ⟪b (e j), x⟫_ℂ • T (b (e j)) := by
        conv_lhs => rw [hrexp]
        simp [map_sum, map_smul]
      have hPx : (∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v i) (u i)) x =
          ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => j.1 < N),
            ⟪b (e j), x⟫_ℂ • T (b (e j)) := by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
        have hpart : ∀ i ∈ Finset.range N,
            (σ i : ℂ) • ⟪u i, x⟫_ℂ • v i =
              if hi : i < d then ⟪b (e ⟨i, hi⟩), x⟫_ℂ • T (b (e ⟨i, hi⟩)) else 0 := fun i _ => by
          by_cases hi : i < d
          · rw [dite_eq_left hi, smul_comm, ← hact i]; simp [u, hi]
          · simp [σ, hi]
        rw [Finset.sum_congr rfl hpart]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i < d)]
        have hzero : ∑ i ∈ (Finset.range N).filter (fun i => ¬ i < d),
            (if hi : i < d then ⟪b (e ⟨i, hi⟩), x⟫_ℂ • T (b (e ⟨i, hi⟩)) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hni : ¬ i < d := (Finset.mem_filter.mp hi).2
            simp [hni]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun i hi => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun j hj => ⟨j.1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, j.2⟩, rfl⟩)
          (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      rw [sub_apply, hTx, hPx]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d)) (fun j => j.1 < N)]
      simp only [not_lt]
      abel
    rw [hdiff]
    have horth_terms : ∀ i ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
        ∀ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
          i ≠ j → ⟪⟪b (e i), x⟫_ℂ • T (b (e i)), ⟪b (e j), x⟫_ℂ • T (b (e j))⟫_ℂ = 0 := by
      intro i _ j _ hij
      rw [inner_smul_left, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left]
      change starRingEnd ℂ ⟪b (e i), x⟫_ℂ * (⟪b (e j), x⟫_ℂ * ⟪(T† ∘L T) (b (e i)), b (e j)⟫_ℂ) = 0
      rw [heig, inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
      have hne : e i ≠ e j := fun h => hij (e.injective h)
      simp [hne]
    have hnorm_sq : ‖∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
        ⟪b (e j), x⟫_ℂ • T (b (e j))‖ ^ 2 =
        ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
          ‖⟪b (e j), x⟫_ℂ‖ ^ 2 * σ j.1 ^ 2 := by
      have hinner : ⟪∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
            ⟪b (e j), x⟫_ℂ • T (b (e j)),
          ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
            ⟪b (e j), x⟫_ℂ • T (b (e j))⟫_ℂ =
          ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
            ((‖⟪b (e j), x⟫_ℂ‖ ^ 2 * σ j.1 ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [inner_self_eq_norm_sq_to_K, norm_smul]
          have hTj : ‖T (b (e j))‖ = σ j.1 := by
            have := hnorm_Tu j.1 j.2
            simpa [u, j.2] using this
          rw [hTj]
          simp [mul_pow]
        · intro i hi hij; exact horth_terms j hj i hi hij.symm
        · intro hnot; exact absurd hj hnot
      have hre := congrArg Complex.re hinner
      have hself : (⟪∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
            ⟪b (e j), x⟫_ℂ • T (b (e j)),
          ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
            ⟪b (e j), x⟫_ℂ • T (b (e j))⟫_ℂ).re =
          ‖∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
            ⟪b (e j), x⟫_ℂ • T (b (e j))‖ ^ 2 := by
        simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) _)
      rw [hself, Complex.re_sum] at hre
      simpa only [Complex.ofReal_re] using hre
    have hle : ‖∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
        ⟪b (e j), x⟫_ℂ • T (b (e j))‖ ^ 2 ≤ (σ N * ‖x‖) ^ 2 := by
      rw [hnorm_sq, mul_pow]
      calc ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
              ‖⟪b (e j), x⟫_ℂ‖ ^ 2 * σ j.1 ^ 2
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
              ‖⟪b (e j), x⟫_ℂ‖ ^ 2 * σ N ^ 2 := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (hσ_nn j.1) (hσ_anti (Finset.mem_filter.mp hj).2) 2
        _ = σ N ^ 2 * ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
              ‖⟪b (e j), x⟫_ℂ‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ ≤ σ N ^ 2 * ∑ j : Fin d, ‖⟪b (e j), x⟫_ℂ‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) (sq_nonneg _)
        _ = σ N ^ 2 * ‖x‖ ^ 2 := by
            congr 1
            rw [e.sum_comp (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2)]
            simpa [tsum_fintype] using (hilbertBasis_hasSum_norm_sq_inner b.toHilbertBasis x).tsum_eq
    nlinarith [norm_nonneg (∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => N ≤ j.1),
        ⟪b (e j), x⟫_ℂ • T (b (e j))), mul_nonneg (hσ_nn N) (norm_nonneg x)]
  have hsv := singularValue_eq_of_schmidt hK hσ_nn hσ_anti hu_orth hv_orth hact herr
  refine ⟨e, hanti, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hsv k]; exact dite_eq_left hk
  · rw [hsv k]; exact dite_eq_right (not_lt.mpr hk)

/-- Any symmetric spectral sum over `singularValue T` (`k < card ι`) equals the corresponding
sum over `Real.sqrt (μ i)` for any orthonormal eigenbasis of `T† ∘L T`. -/
theorem sum_singularValue_eq_sum_sqrt_of_eigenbasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : H₁ →L[ℂ] H₂) (b : OrthonormalBasis ι ℂ H₁) (μ : ι → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (heig : ∀ i, (T† ∘L T) (b i) = (μ i : ℂ) • b i)
    (f : ℝ → ℝ) :
    ∑ k : Fin (Fintype.card ι), f (singularValue T k.1) = ∑ i : ι, f (Real.sqrt (μ i)) := by
  obtain ⟨e, _, hlt, _⟩ := exists_equiv_singularValue_eq_sqrt_of_eigenbasis T b μ hμ_nn heig
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hlt k.1 k.2]

/-- Schatten `p`-norm power from any orthonormal eigenbasis of `T† ∘L T`. -/
theorem schattenNorm_rpow_eq_sum_of_eigenbasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : H₁ →L[ℂ] H₂) (b : OrthonormalBasis ι ℂ H₁) (μ : ι → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (heig : ∀ i, (T† ∘L T) (b i) = (μ i : ℂ) • b i)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm p T ^ p = ∑ i : ι, Real.sqrt (μ i) ^ p := by
  obtain ⟨e, _, hlt, hge⟩ := exists_equiv_singularValue_eq_sqrt_of_eigenbasis T b μ hμ_nn heig
  rw [schattenNorm_rpow hp T, tsum_eq_sum (s := Finset.range (Fintype.card ι))]
  · rw [← Fin.sum_univ_eq_sum_range, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlt k.1 k.2]
  · intro k hk
    rw [hge k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), Real.zero_rpow hp.ne']

/-- Unitary invariance of singular values on Hilbert spaces: pre- and post-composing with
linear isometry equivalences preserves every `singularValue`. -/
theorem singularValue_comp_isometryEquiv
    {H₀ H₃ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (U : H₂ ≃ₗᵢ[ℂ] H₃) (V : H₀ ≃ₗᵢ[ℂ] H₁) (k : ℕ) :
    singularValue (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      V.toLinearIsometry.toContinuousLinearMap) k = singularValue T k := by
  let Uc : H₂ →L[ℂ] H₃ := U.toLinearIsometry.toContinuousLinearMap
  let Vc : H₀ →L[ℂ] H₁ := V.toLinearIsometry.toContinuousLinearMap
  let Usc : H₃ →L[ℂ] H₂ := U.symm.toLinearIsometry.toContinuousLinearMap
  let Vsc : H₁ →L[ℂ] H₀ := V.symm.toLinearIsometry.toContinuousLinearMap
  have hUc : ‖Uc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Uc]
  have hVc : ‖Vc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Vc]
  have hUsc : ‖Usc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Usc]
  have hVsc : ‖Vsc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Vsc]
  have h1 : singularValue (Uc ∘L T ∘L Vc) k ≤ singularValue T k := by
    have hle := singularValue_comp_le hK Uc Vc k
    have hmul : ‖Uc‖ * ‖Vc‖ ≤ 1 := by nlinarith [norm_nonneg Uc, norm_nonneg Vc]
    exact hle.trans ((mul_le_mul_of_nonneg_right hmul (singularValue_nonneg T k)).trans_eq (one_mul _))
  have hK' : IsCompactOperator (Uc ∘L T ∘L Vc) := by
    rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (hK.comp_clm _).clm_comp _
  have h2 : singularValue T k ≤ singularValue (Uc ∘L T ∘L Vc) k := by
    have heq : T = Usc ∘L (Uc ∘L T ∘L Vc) ∘L Vsc := by ext x; simp [Uc, Vc, Usc, Vsc]
    conv_lhs => rw [heq]
    have hle := singularValue_comp_le hK' Usc Vsc k
    have hmul : ‖Usc‖ * ‖Vsc‖ ≤ 1 := by nlinarith [norm_nonneg Usc, norm_nonneg Vsc]
    exact hle.trans ((mul_le_mul_of_nonneg_right hmul (singularValue_nonneg _ k)).trans_eq (one_mul _))
  exact le_antisymm h1 h2

end EigenbasisSpectralFormula

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `opTrace` and `hsNorm^2` of a non-symmetric `2×2` matrix match
`Matrix.trace` and `(Aᴴ * A).trace.re` exactly. -/
example :
    opTrace (matToCLM (!![(1 : ℂ), 2; 0, 3])) = 4 ∧
      hsNorm (matToCLM (!![(1 : ℂ), 2; 0, 3])) ^ 2 = 14 := by
  refine ⟨?_, ?_⟩
  · rw [opTrace_matToCLM]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  · rw [hsNorm_sq_matToCLM]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num

end MatrixInequalities.LibF
