/-
Foundations of `LibF` (`matrix-inequalities`):
Finite-Dimensional Matrix Singular Values & Schatten `S_p` Norms.

Builds directly atop `MatrixOperatorBridge` and `LibOp`:
1. `matrixSingularValue A k` and `matrixSchattenNorm p A` with exact finite-sum formulas
   `‖A‖_{S_p}^p = ∑ k : Fin (Fintype.card n), σ_k(A)^p`.
2. Two-sided unitary invariance (`σ_k(U A V) = σ_k(A)`, `‖U A V‖_{S_p} = ‖A‖_{S_p}`) and
   adjoint invariance (`σ_k(Aᴴ) = σ_k(A)`, `‖Aᴴ‖_{S_p} = ‖A‖_{S_p}`).
3. Exact spectral formulas for diagonal matrices, Hermitian matrices, PSD matrices,
   even-integer Schatten powers (`‖A‖_{2k}^{2k} = Re tr((Aᴴ A)^k)`), and block-diagonal
   additivity (`‖fromBlocks X 0 0 Y‖_{S_p}^p = ‖X‖_{S_p}^p + ‖Y‖_{S_p}^p`).
4. Lifted Schatten triangle inequality, Noncommutative Hölder, trace Hölder duality, and
   Rotfel'd `0 < p ≤ 1` quasi-triangle inequality on finite complex matrices.
-/
import MatrixInequalities.LibF.MatrixOperatorBridge
import MatrixInequalities.LibOp.NoncommutativeHolder
import MatrixInequalities.LibOp.Rotfeld

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section MatrixSchattenCore

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- The `k`-th singular value `σ_k(A)` of a complex matrix `A : Matrix m n ℂ`,
defined via the canonical `LibOp` operator `matToCLM A`. -/
noncomputable def matrixSingularValue [DecidableEq n] (A : Matrix m n ℂ) (k : ℕ) : ℝ :=
  singularValue (matToCLM A) k

/-- The Schatten `p`-norm `‖A‖_{S_p} = (∑_k σ_k(A)^p)^{1/p}` of a complex matrix `A : Matrix m n ℂ`,
coinciding identically with `LibOp.schattenNorm p (matToCLM A)`. -/
noncomputable def matrixSchattenNorm [DecidableEq n] (p : ℝ) (A : Matrix m n ℂ) : ℝ :=
  schattenNorm p (matToCLM A)

theorem matrixSingularValue_nonneg [DecidableEq n] (A : Matrix m n ℂ) (k : ℕ) :
    0 ≤ matrixSingularValue A k :=
  singularValue_nonneg _ k

theorem antitone_matrixSingularValue [DecidableEq n] (A : Matrix m n ℂ) :
    Antitone (matrixSingularValue A) :=
  antitone_singularValue (isCompactOperator_matToCLM A)

theorem matrixSingularValue_zero_eq_opNorm [DecidableEq n] (A : Matrix m n ℂ) :
    matrixSingularValue A 0 = ‖matToCLM A‖ :=
  singularValue_zero_eq_norm (isCompactOperator_matToCLM A)

theorem matrixSingularValue_eq_zero_of_ge [DecidableEq n] (A : Matrix m n ℂ)
    {k : ℕ} (hk : Fintype.card n ≤ k) : matrixSingularValue A k = 0 :=
  singularValue_eq_zero_of_hasRankLe (hasRankLe_matToCLM_right A) hk

theorem matrixSingularValue_eq_zero_of_ge_left [DecidableEq n] (A : Matrix m n ℂ)
    {k : ℕ} (hk : Fintype.card m ≤ k) : matrixSingularValue A k = 0 :=
  singularValue_eq_zero_of_hasRankLe (hasRankLe_matToCLM_left A) hk

theorem matrixSchattenNorm_nonneg [DecidableEq n] (p : ℝ) (A : Matrix m n ℂ) :
    0 ≤ matrixSchattenNorm p A :=
  schattenNorm_nonneg p _

@[simp]
theorem matrixSchattenNorm_zero [DecidableEq n] {p : ℝ} (hp : 0 < p) :
    matrixSchattenNorm p (0 : Matrix m n ℂ) = 0 := by
  simp [matrixSchattenNorm, schattenNorm_zero hp]

theorem matrixSchattenNorm_smul [DecidableEq n] {p : ℝ} (hp : 0 < p) (c : ℂ) (A : Matrix m n ℂ) :
    matrixSchattenNorm p (c • A) = ‖c‖ * matrixSchattenNorm p A := by
  simp only [matrixSchattenNorm, matToCLM_smul]
  exact schattenNorm_smul hp (isCompactOperator_matToCLM A) c

theorem matrixSchattenNorm_neg [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n ℂ) :
    matrixSchattenNorm p (-A) = matrixSchattenNorm p A := by
  simp only [matrixSchattenNorm, matToCLM_neg]
  exact schattenNorm_neg hp (isCompactOperator_matToCLM A)

/-- Exact finite-sum formula for `‖A‖_{S_p}^p`. -/
theorem matrixSchattenNorm_rpow_eq_sum [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n ℂ) :
    matrixSchattenNorm p A ^ p = ∑ k : Fin (Fintype.card n), matrixSingularValue A k.1 ^ p := by
  unfold matrixSchattenNorm matrixSingularValue
  rw [schattenNorm_rpow hp (matToCLM A), tsum_eq_sum (s := Finset.range (Fintype.card n))]
  · exact (Fin.sum_univ_eq_sum_range (fun k => singularValue (matToCLM A) k ^ p) _).symm
  · intro k hk
    rw [singularValue_eq_zero_of_hasRankLe (hasRankLe_matToCLM_right A)
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), Real.zero_rpow hp.ne']

/-- Exact finite-sum formula `‖A‖_{S_p} = (∑_{k < card n} σ_k(A)^p)^{1/p}`. -/
theorem matrixSchattenNorm_eq_sum_rpow [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n ℂ) :
    matrixSchattenNorm p A = (∑ k : Fin (Fintype.card n), matrixSingularValue A k.1 ^ p) ^ p⁻¹ := by
  rw [← matrixSchattenNorm_rpow_eq_sum hp A, ← Real.rpow_mul (matrixSchattenNorm_nonneg p A),
    mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Adjoint invariance of matrix singular values: `σ_k(Aᴴ) = σ_k(A)`. -/
theorem matrixSingularValue_conjTranspose [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (k : ℕ) :
    matrixSingularValue Aᴴ k = matrixSingularValue A k := by
  simp only [matrixSingularValue, matToCLM_conjTranspose]
  exact singularValue_adjoint (isCompactOperator_matToCLM A) k

/-- Adjoint invariance of matrix Schatten norms: `‖Aᴴ‖_{S_p} = ‖A‖_{S_p}`. -/
theorem matrixSchattenNorm_conjTranspose [DecidableEq m] [DecidableEq n]
    (p : ℝ) (A : Matrix m n ℂ) :
    matrixSchattenNorm p Aᴴ = matrixSchattenNorm p A := by
  simp only [matrixSchattenNorm, matToCLM_conjTranspose]
  exact schattenNorm_adjoint (isCompactOperator_matToCLM A)

/-- **Two-Sided Unitary Invariance of Matrix Singular Values:**
`σ_k(U * A * V) = σ_k(A)` for all unitary `U, V`. -/
theorem matrixSingularValue_unitary_mul_unitary [DecidableEq m] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) (V : Matrix.unitaryGroup n ℂ) (k : ℕ) :
    matrixSingularValue ((U : Matrix m m ℂ) * A * (V : Matrix n n ℂ)) k =
      matrixSingularValue A k := by
  unfold matrixSingularValue
  have hcomp : matToCLM ((U : Matrix m m ℂ) * A * (V : Matrix n n ℂ)) =
      (unitaryToLinearIsometryEquiv U).toLinearIsometry.toContinuousLinearMap ∘L matToCLM A ∘L
        (unitaryToLinearIsometryEquiv V).toLinearIsometry.toContinuousLinearMap := by
    rw [Matrix.mul_assoc, matToCLM_mul, matToCLM_mul]
    ext x i; rfl
  rw [hcomp]
  exact singularValue_comp_isometryEquiv (isCompactOperator_matToCLM A)
    (unitaryToLinearIsometryEquiv U) (unitaryToLinearIsometryEquiv V) k

/-- **Two-Sided Unitary Invariance of Matrix Schatten Norms:**
`‖U * A * V‖_{S_p} = ‖A‖_{S_p}` for all unitary `U, V`. -/
theorem matrixSchattenNorm_unitary_mul_unitary [DecidableEq m] [DecidableEq n]
    (p : ℝ) (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    matrixSchattenNorm p ((U : Matrix m m ℂ) * A * (V : Matrix n n ℂ)) =
      matrixSchattenNorm p A := by
  have hfn : (fun k : ℕ => singularValue (matToCLM ((U : Matrix m m ℂ) * A * (V : Matrix n n ℂ))) k ^ p) =
      fun k : ℕ => singularValue (matToCLM A) k ^ p := by
    funext k
    exact congrArg (· ^ p) (matrixSingularValue_unitary_mul_unitary U A V k)
  unfold matrixSchattenNorm schattenNorm
  rw [hfn]

/-- Helper: `((matToCLM A)† ∘L matToCLM A)` acts on the eigenvector basis of `Aᴴ * A` by its
eigenvalues. -/
theorem adjoint_comp_matToCLM_eigenvectorBasis [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (hH : (Aᴴ * A).IsHermitian) (i : n) :
    ((matToCLM A)† ∘L matToCLM A) (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  rw [← matToCLM_conjTranspose, ← matToCLM_mul]
  ext j
  rw [matToCLM_apply]
  exact congrFun (hH.mulVec_eigenvectorBasis i) j

/-- Exact Schatten `p`-norm power of a diagonal matrix:
`‖diagonal d‖_{S_p}^p = ∑ i, ‖d i‖^p`. -/
theorem matrixSchattenNorm_rpow_diagonal [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (d : n → ℂ) :
    matrixSchattenNorm p (Matrix.diagonal d) ^ p = ∑ i : n, ‖d i‖ ^ p := by
  let b := EuclideanSpace.basisFun n ℂ
  have hmul : (matToCLM (Matrix.diagonal d))† ∘L matToCLM (Matrix.diagonal d) =
      matToCLM (Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ))) := by
    rw [← matToCLM_conjTranspose, ← matToCLM_mul]
    congr 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    change starRingEnd ℂ (d i) * d i = _
    rw [Complex.conj_mul']; push_cast; rfl
  have heig : ∀ i : n, ((matToCLM (Matrix.diagonal d))† ∘L matToCLM (Matrix.diagonal d)) (b i) =
      ((‖d i‖ ^ 2 : ℝ) : ℂ) • b i := fun i => by
    rw [hmul]
    ext j
    simp only [matToCLM_apply, Matrix.mulVec_diagonal, b, EuclideanSpace.basisFun_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h := schattenNorm_rpow_eq_sum_of_eigenbasis (matToCLM (Matrix.diagonal d)) b
    (fun i => ‖d i‖ ^ 2) (fun i => sq_nonneg _) heig hp
  simpa [matrixSchattenNorm, Real.sqrt_sq (norm_nonneg _)] using h

/-- Exact Schatten `p`-norm power of a Hermitian matrix:
`‖A‖_{S_p}^p = ∑ i, |λ_i(A)|^p`. -/
theorem matrixSchattenNorm_rpow_hermitian [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {p : ℝ} (hp : 0 < p) :
    matrixSchattenNorm p A ^ p = ∑ i : n, |hA.eigenvalues i| ^ p := by
  set U := hA.eigenvectorUnitary
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = (U : Matrix n n ℂ) * D * ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [matrixSchattenNorm_unitary_mul_unitary, matrixSchattenNorm_rpow_diagonal hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.norm_real]

/-- Exact Schatten `p`-norm power of a PSD matrix: `‖A‖_{S_p}^p = ∑ i, λ_i(A)^p`. -/
theorem matrixSchattenNorm_rpow_posSemidef [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    matrixSchattenNorm p A ^ p = ∑ i : n, hA.isHermitian.eigenvalues i ^ p := by
  have hH : A.IsHermitian := hA.isHermitian
  rw [matrixSchattenNorm_rpow_hermitian hH hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (hH.posSemidef_iff_eigenvalues_nonneg.mp hA i)]

/-- Exact even-integer Schatten norm identity:
`‖A‖_{S_{2k}}^{2k} = Re tr((Aᴴ A)^k)` for every `k ≥ 1`. -/
theorem matrixSchattenNorm_rpow_two_mul_nat [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) {k : ℕ} (hk : 0 < k) :
    matrixSchattenNorm (2 * k : ℝ) A ^ (2 * k : ℝ) = (((Aᴴ * A) ^ k).trace).re := by
  have hAA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : (Aᴴ * A).IsHermitian := hAA.isHermitian
  have hμ_nn : ∀ i : n, 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hAA
  have h2k : (0 : ℝ) < 2 * k := by positivity
  rw [matrixSchattenNorm, schattenNorm_rpow_eq_sum_of_eigenbasis (matToCLM A) hH.eigenvectorBasis
    hH.eigenvalues hμ_nn (adjoint_comp_matToCLM_eigenvectorBasis A hH) h2k]
  have hpow : ∀ i : n, Real.sqrt (hH.eigenvalues i) ^ (2 * k : ℝ) = hH.eigenvalues i ^ k := fun i => by
    rw [show (2 * k : ℝ) = (2 : ℝ) * (k : ℝ) by ring, Real.rpow_mul (Real.sqrt_nonneg _),
      Real.rpow_two, Real.sq_sqrt (hμ_nn i), Real.rpow_natCast]
  simp_rw [hpow]
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hspec : Aᴴ * A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hspec_pow : ∀ r : ℕ, (Aᴴ * A) ^ r = U * D ^ r * star U := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact (Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2).symm
    | succ r ih =>
      rw [pow_succ, pow_succ, ih, hspec]
      calc U * D ^ r * star U * (U * D * star U)
          = U * D ^ r * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ r * D) * star U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hspec_pow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  have hDk : D ^ k = Matrix.diagonal (fun i => ((hH.eigenvalues i ^ k : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_pow]
    congr 1; ext i; simp
  rw [hDk, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re]

/-- **Block-Diagonal Additivity of Schatten `S_p` Powers:**
`‖fromBlocks X 0 0 Y‖_{S_p}^p = ‖X‖_{S_p}^p + ‖Y‖_{S_p}^p` for all `p > 0`. -/
theorem matrixSchattenNorm_rpow_fromBlocks_diag [DecidableEq m] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    matrixSchattenNorm p (Matrix.fromBlocks X 0 0 Y) ^ p =
      matrixSchattenNorm p X ^ p + matrixSchattenNorm p Y ^ p := by
  have hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hYY : (Yᴴ * Y).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Y
  have HX : (Xᴴ * X).IsHermitian := hXX.isHermitian
  have HY : (Yᴴ * Y).IsHermitian := hYY.isHermitian
  set UX : Matrix m m ℂ := (HX.eigenvectorUnitary : Matrix m m ℂ)
  set UY : Matrix n n ℂ := (HY.eigenvectorUnitary : Matrix n n ℂ)
  set DX : Matrix m m ℂ := Matrix.diagonal (RCLike.ofReal ∘ HX.eigenvalues)
  set DY : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ HY.eigenvalues)
  have hM_mul : (Matrix.fromBlocks X 0 0 Y)ᴴ * Matrix.fromBlocks X 0 0 Y =
      Matrix.fromBlocks (Xᴴ * X) 0 0 (Yᴴ * Y) := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp
  have hUblk_mem : Matrix.fromBlocks UX 0 0 UY ∈ Matrix.unitaryGroup (m ⊕ n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Matrix.fromBlocks UX 0 0 UY * (Matrix.fromBlocks UX 0 0 UY)ᴴ = 1
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have h1 : UX * UXᴴ = 1 := Unitary.mul_star_self_of_mem HX.eigenvectorUnitary.2
    have h2 : UY * UYᴴ = 1 := Unitary.mul_star_self_of_mem HY.eigenvectorUnitary.2
    simp [h1, h2, Matrix.fromBlocks_one]
  set Ublk : Matrix.unitaryGroup (m ⊕ n) ℂ := ⟨Matrix.fromBlocks UX 0 0 UY, hUblk_mem⟩
  let b : OrthonormalBasis (m ⊕ n) ℂ (EuclideanSpace ℂ (m ⊕ n)) :=
    (EuclideanSpace.basisFun (m ⊕ n) ℂ).map (unitaryToLinearIsometryEquiv Ublk)
  let μ : m ⊕ n → ℝ := Sum.elim HX.eigenvalues HY.eigenvalues
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i => by
    cases i with
    | inl i => exact HX.posSemidef_iff_eigenvalues_nonneg.mp hXX i
    | inr j => exact HY.posSemidef_iff_eigenvalues_nonneg.mp hYY j
  have hspecX : (Xᴴ * X) * UX = UX * DX := by
    have h1 : Xᴴ * X = UX * DX * star UX := by
      simpa [UX, DX, Unitary.conjStarAlgAut_apply] using HX.spectral_theorem
    rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.star_mul_self_of_mem HX.eigenvectorUnitary.2,
      Matrix.mul_one]
  have hspecY : (Yᴴ * Y) * UY = UY * DY := by
    have h1 : Yᴴ * Y = UY * DY * star UY := by
      simpa [UY, DY, Unitary.conjStarAlgAut_apply] using HY.spectral_theorem
    rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.star_mul_self_of_mem HY.eigenvectorUnitary.2,
      Matrix.mul_one]
  have heig : ∀ i : m ⊕ n,
      ((matToCLM (Matrix.fromBlocks X 0 0 Y))† ∘L matToCLM (Matrix.fromBlocks X 0 0 Y)) (b i) =
        (μ i : ℂ) • b i := fun i => by
    rw [← matToCLM_conjTranspose, ← matToCLM_mul, hM_mul]
    have hbi : b i = matToCLM (Ublk : Matrix (m ⊕ n) (m ⊕ n) ℂ)
        (EuclideanSpace.basisFun (m ⊕ n) ℂ i) := by
      simp [b]
    rw [hbi, ← ContinuousLinearMap.comp_apply, ← matToCLM_mul]
    have hmul : Matrix.fromBlocks (Xᴴ * X) 0 0 (Yᴴ * Y) * (Ublk : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
        (Ublk : Matrix (m ⊕ n) (m ⊕ n) ℂ) * Matrix.diagonal (RCLike.ofReal ∘ μ) := by
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ μ) = Matrix.fromBlocks DX 0 0 DY := by
        ext (a | a) (c | c) <;> simp [DX, DY, μ, Matrix.diagonal_apply]
      rw [hdiag]
      change Matrix.fromBlocks (Xᴴ * X) 0 0 (Yᴴ * Y) * Matrix.fromBlocks UX 0 0 UY =
        Matrix.fromBlocks UX 0 0 UY * Matrix.fromBlocks DX 0 0 DY
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hspecX, hspecY]
    rw [hmul, matToCLM_mul, ContinuousLinearMap.comp_apply]
    have hdiag_act : matToCLM (Matrix.diagonal (RCLike.ofReal ∘ μ))
        (EuclideanSpace.basisFun (m ⊕ n) ℂ i) =
        (μ i : ℂ) • EuclideanSpace.basisFun (m ⊕ n) ℂ i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [matToCLM_apply, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply]
      · simp [matToCLM_apply, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply, hji]
    rw [hdiag_act, map_smul]
  have hLHS := schattenNorm_rpow_eq_sum_of_eigenbasis (matToCLM (Matrix.fromBlocks X 0 0 Y)) b
    μ hμ_nn heig hp
  have hX := schattenNorm_rpow_eq_sum_of_eigenbasis (matToCLM X) HX.eigenvectorBasis
    HX.eigenvalues (HX.posSemidef_iff_eigenvalues_nonneg.mp hXX)
    (adjoint_comp_matToCLM_eigenvectorBasis X HX) hp
  have hY := schattenNorm_rpow_eq_sum_of_eigenbasis (matToCLM Y) HY.eigenvectorBasis
    HY.eigenvalues (HY.posSemidef_iff_eigenvalues_nonneg.mp hYY)
    (adjoint_comp_matToCLM_eigenvectorBasis Y HY) hp
  unfold matrixSchattenNorm
  rw [hLHS, hX, hY, Fintype.sum_sum_type]
  rfl

/-- Schatten triangle inequality on matrices (`1 ≤ p`). -/
theorem matrixSchattenNorm_add_le [DecidableEq n] {p : ℝ} (hp : 1 ≤ p) (A B : Matrix m n ℂ) :
    matrixSchattenNorm p (A + B) ≤ matrixSchattenNorm p A + matrixSchattenNorm p B := by
  have hp0 : 0 < p := by linarith
  simp only [matrixSchattenNorm, matToCLM_add]
  exact schattenNorm_add_le hp (isSchatten_matToCLM A hp0) (isSchatten_matToCLM B hp0)

/-- Noncommutative Hölder inequality on matrices (`1 ≤ p, q, r`, `p⁻¹ + q⁻¹ = r⁻¹`). -/
theorem matrixSchattenNorm_mul_holder [DecidableEq m] [DecidableEq n]
    {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = r⁻¹)
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    matrixSchattenNorm r (A * B) ≤ matrixSchattenNorm p A * matrixSchattenNorm q B := by
  simp only [matrixSchattenNorm, matToCLM_mul]
  exact schattenNorm_comp_holder hp hq hr hpqr
    (isSchatten_matToCLM A (by linarith)) (isSchatten_matToCLM B (by linarith))

/-- Trace Hölder duality on matrices (`1 ≤ p, q`, `p⁻¹ + q⁻¹ = 1`):
`‖(A * B).trace‖ ≤ ‖A‖_{S_p} * ‖B‖_{S_q}`. -/
theorem norm_trace_mul_le_matrixSchattenNorm [DecidableEq m] [DecidableEq n]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p⁻¹ + q⁻¹ = 1)
    (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    ‖(A * B).trace‖ ≤ matrixSchattenNorm p A * matrixSchattenNorm q B := by
  rw [← opTrace_matToCLM (A * B), matToCLM_mul]
  exact norm_opTrace_comp_le_schattenNorm_mul hp hq hpq
    (isSchatten_matToCLM A (by linarith)) (isSchatten_matToCLM B (by linarith))

/-- Rotfel'd `0 < p ≤ 1` Schatten quasi-triangle inequality on matrices. -/
theorem matrixSchattenNorm_rpow_add_le_of_le_one [DecidableEq n]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (A B : Matrix m n ℂ) :
    matrixSchattenNorm p (A + B) ^ p ≤
      matrixSchattenNorm p A ^ p + matrixSchattenNorm p B ^ p := by
  simp only [matrixSchattenNorm, matToCLM_add]
  exact schattenNorm_rpow_add_le_of_le_one hp0 hp1
    (isSchatten_matToCLM A hp0) (isSchatten_matToCLM B hp0)

end MatrixSchattenCore

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: exact `S_3^3` norm of `diag(2, 3)` equals `35`, exact `S_2^2` norm of a
non-symmetric `2×2` matrix equals `6`, and adjoint invariance holds on a non-Hermitian matrix. -/
example :
    matrixSchattenNorm 3 (Matrix.diagonal (![(2 : ℂ), 3])) ^ (3 : ℝ) = 35 ∧
      matrixSchattenNorm 2 (!![(1 : ℂ), 2; 0, 1]) ^ (2 : ℝ) = 6 ∧
      matrixSchattenNorm 3 (!![(1 : ℂ), 2; 0, 1])ᴴ =
        matrixSchattenNorm 3 (!![(1 : ℂ), 2; 0, 1]) := by
  refine ⟨?_, ?_, matrixSchattenNorm_conjTranspose 3 _⟩
  · rw [matrixSchattenNorm_rpow_diagonal (by norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  · have h := hsNorm_sq_matToCLM (!![(1 : ℂ), 2; 0, 1])
    have hpow : matrixSchattenNorm 2 (!![(1 : ℂ), 2; 0, 1]) ^ (2 : ℝ) =
        hsNorm (matToCLM (!![(1 : ℂ), 2; 0, 1])) ^ 2 := by
      simp [matrixSchattenNorm, hsNorm]
    rw [hpow, h]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num

end MatrixInequalities.LibF
