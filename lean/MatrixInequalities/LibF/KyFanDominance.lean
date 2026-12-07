/-
Foundations of `LibF` (`matrix-inequalities`):
Ky Fan Dominance Principle, General Karamata Convex-Increasing Majorization,
and Hermitian Ky Fan Trace Maximum Principle.

Builds directly atop `MatrixSchatten` and `RHLinalg.VonNeumann`:
1. `matrixKyFanNorm A k := ∑_{j < k} σ_j(A)` with unitary/adjoint invariance and subadditivity.
2. **General Karamata / Hardy–Littlewood–Pólya Majorization (`sum_comp_le_of_submajorizes_Ici`,
   `sum_comp_le_of_submajorizes`):** for EVERY `ConvexOn ℝ (Set.Ici c) f` that is
   `MonotoneOn f (Set.Ici c)` (zero smoothness assumptions), weak submajorization implies
   `∑_{k < N} f(a_k) ≤ ∑_{k < N} f(b_k)`.
3. **Fan Dominance Principle (`fan_dominance_convex`, `fan_dominance_schatten_rpow`,
   `fan_dominance_schatten`):** Ky Fan dominance `F_k(A) ≤ F_k(B)` (`∀ k ≤ d`) implies
   `∑ f(σ_j(A)) ≤ ∑ f(σ_j(B))` for every convex non-decreasing `f` on `[0, ∞)` and
   `‖A‖_{S_p} ≤ ‖B‖_{S_p}` for all `p ≥ 1`.
4. **Hermitian Ky Fan Trace Maximum Principle (`re_trace_proj_mul_le_sum_eigenvalues₀`):**
   for any orthogonal projection `P` with `Re tr(P) = m` and Hermitian `H`,
   `Re tr(P H) ≤ ∑_{k < m} λ_k(H)`.
-/
import MatrixInequalities.LibF.MatrixSchatten
import MatrixInequalities.FormalMath.LinAlg.VonNeumann

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section MatrixKyFanBasics

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Ky Fan `k`-norm `F_k(A) = ∑_{j < k} σ_j(A)` of a complex matrix `A`. -/
noncomputable def matrixKyFanNorm [DecidableEq n] (A : Matrix m n ℂ) (k : ℕ) : ℝ :=
  kyFanNorm (matToCLM A) k

theorem matrixKyFanNorm_eq_sum [DecidableEq n] (A : Matrix m n ℂ) (k : ℕ) :
    matrixKyFanNorm A k = ∑ j ∈ Finset.range k, matrixSingularValue A j := rfl

theorem matrixKyFanNorm_nonneg [DecidableEq n] (A : Matrix m n ℂ) (k : ℕ) :
    0 ≤ matrixKyFanNorm A k := by
  rw [matrixKyFanNorm_eq_sum]
  exact Finset.sum_nonneg fun j _ => matrixSingularValue_nonneg A j

@[simp]
theorem matrixKyFanNorm_zero [DecidableEq n] (k : ℕ) :
    matrixKyFanNorm (0 : Matrix m n ℂ) k = 0 := by
  simp [matrixKyFanNorm, kyFanNorm]

theorem matrixKyFanNorm_add_le [DecidableEq n] (A B : Matrix m n ℂ) (k : ℕ) :
    matrixKyFanNorm (A + B) k ≤ matrixKyFanNorm A k + matrixKyFanNorm B k := by
  simp only [matrixKyFanNorm, matToCLM_add]
  exact kyFanNorm_add_le (isCompactOperator_matToCLM A) (isCompactOperator_matToCLM B) k

theorem matrixKyFanNorm_conjTranspose [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (k : ℕ) :
    matrixKyFanNorm Aᴴ k = matrixKyFanNorm A k := by
  rw [matrixKyFanNorm_eq_sum, matrixKyFanNorm_eq_sum]
  exact Finset.sum_congr rfl fun j _ => matrixSingularValue_conjTranspose A j

theorem matrixKyFanNorm_unitary_mul_unitary [DecidableEq m] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) (V : Matrix.unitaryGroup n ℂ) (k : ℕ) :
    matrixKyFanNorm ((U : Matrix m m ℂ) * A * (V : Matrix n n ℂ)) k = matrixKyFanNorm A k := by
  rw [matrixKyFanNorm_eq_sum, matrixKyFanNorm_eq_sum]
  exact Finset.sum_congr rfl fun j _ => matrixSingularValue_unitary_mul_unitary U A V j

end MatrixKyFanBasics

/-! ## General Karamata Convex-Increasing Majorization & Fan Dominance Principle -/

section KaramataAndFanDominance

/-- Abel summation helper: if `f : ℕ → ℝ` is nonnegative and antitone, and partial sums
`∑_{k < m} d_k ≤ 0` for all `m ≤ N`, then `∑_{k < N} f_k d_k ≤ 0`. -/
private lemma sum_mul_nonpos_of_antitone {d : ℕ → ℝ} {N : ℕ} :
    ∀ (f : ℕ → ℝ), (∀ k, 0 ≤ f k) → Antitone f →
      (∀ m ≤ N, ∑ k ∈ Finset.range m, d k ≤ 0) →
      ∑ k ∈ Finset.range N, f k * d k ≤ 0 := by
  induction N with
  | zero => intro _ _ _ _; simp
  | succ r ih =>
    intro f hf_nn hf_anti hDr
    have hs : ∑ k ∈ Finset.range (r + 1), f k * d k =
        f r * (∑ k ∈ Finset.range (r + 1), d k) +
          ∑ k ∈ Finset.range r, max (f k - f r) 0 * d k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have heq : ∑ k ∈ Finset.range r, max (f k - f r) 0 * d k =
          (∑ k ∈ Finset.range r, f k * d k) - ∑ k ∈ Finset.range r, f r * d k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [max_eq_left (sub_nonneg.mpr (hf_anti (Finset.mem_range.mp hk).le))]
        ring
      linarith
    rw [hs]
    refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hf_nn r) (hDr (r + 1) le_rfl)) ?_
    exact ih (fun k => max (f k - f r) 0) (fun _ => le_max_right _ _)
      (fun i j hij => max_le_max_right 0 (sub_le_sub_right (hf_anti hij) (f r)))
      (fun m hm => hDr m (hm.trans (Nat.le_succ r)))

/-- Secant-slope monotonicity for any convex function on `Set.Ici c`. -/
private lemma secant_le_secant_of_convexOn {f : ℝ → ℝ} {c w x y : ℝ}
    (hf : ConvexOn ℝ (Set.Ici c) f) (hcw : c ≤ w) (hwx : w < x) (hxy : x < y) :
    (f x - f w) / (x - w) ≤ (f y - f x) / (y - x) := by
  have hwy : 0 < y - w := by linarith
  have hxw : 0 < x - w := by linarith
  have hyx : 0 < y - x := by linarith
  let t : ℝ := (x - w) / (y - w)
  have ht0 : 0 ≤ t := div_nonneg hxw.le hwy.le
  have h1t : 0 ≤ 1 - t := by
    dsimp only [t]
    rw [sub_nonneg, div_le_one hwy]
    linarith
  have hcomb : (1 - t) • w + t • y = x := by
    simp only [smul_eq_mul, t]
    field_simp [hwy.ne']
    ring
  have hconv := hf.2 hcw (show c ≤ y by linarith) h1t ht0 (by ring)
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  have hmul : (y - w) * f x ≤ (y - x) * f w + (x - w) * f y := by
    have h1 := mul_le_mul_of_nonneg_left hconv hwy.le
    have hrhs : (y - w) * ((1 - t) * f w + t * f y) = (y - x) * f w + (x - w) * f y := by
      dsimp only [t]; field_simp [hwy.ne']; ring
    linarith
  rw [div_le_div_iff₀ hxw hyx]
  nlinarith

/-- Right derivative `D_+ f(x) = inf_{y > x} (f y - f x) / (y - x)` for convex increasing `f`. -/
private noncomputable def rightSlope (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ y : ℝ, x < y ∧ s = (f y - f x) / (y - x)}

private lemma rightSlope_nonneg {f : ℝ → ℝ} {c x : ℝ}
    (hmono : MonotoneOn f (Set.Ici c)) (hcx : c ≤ x) :
    0 ≤ rightSlope f x := by
  refine Real.sInf_nonneg fun s hs => ?_
  rcases hs with ⟨y, hxy, rfl⟩
  have hcy : c ≤ y := le_trans hcx hxy.le
  exact div_nonneg (sub_nonneg.mpr (hmono hcx hcy hxy.le)) (sub_pos.mpr hxy).le

private lemma rightSlope_bddBelow {f : ℝ → ℝ} {c x : ℝ}
    (hmono : MonotoneOn f (Set.Ici c)) (hcx : c ≤ x) :
    BddBelow {s : ℝ | ∃ y : ℝ, x < y ∧ s = (f y - f x) / (y - x)} :=
  ⟨0, fun _ ⟨_, hxy, hs⟩ => hs ▸ div_nonneg
    (sub_nonneg.mpr (hmono hcx (le_trans hcx hxy.le) hxy.le)) (sub_pos.mpr hxy).le⟩

private lemma rightSlope_le_secant {f : ℝ → ℝ} {c x y : ℝ}
    (hmono : MonotoneOn f (Set.Ici c)) (hcx : c ≤ x) (hxy : x < y) :
    rightSlope f x ≤ (f y - f x) / (y - x) :=
  csInf_le (rightSlope_bddBelow hmono hcx) ⟨y, hxy, rfl⟩

private lemma secant_le_rightSlope {f : ℝ → ℝ} {c w x : ℝ}
    (hf : ConvexOn ℝ (Set.Ici c) f) (hcw : c ≤ w) (hwx : w < x) :
    (f x - f w) / (x - w) ≤ rightSlope f x := by
  refine le_csInf ⟨(f (x + 1) - f x) / ((x + 1) - x), x + 1, by linarith, rfl⟩ ?_
  rintro _ ⟨y, hxy, rfl⟩
  exact secant_le_secant_of_convexOn hf hcw hwx hxy

private lemma sub_le_rightSlope_mul_sub {f : ℝ → ℝ} {c x y : ℝ}
    (hf : ConvexOn ℝ (Set.Ici c) f) (hmono : MonotoneOn f (Set.Ici c))
    (hcx : c ≤ x) (hcy : c ≤ y) :
    f x - f y ≤ rightSlope f x * (x - y) := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have h := secant_le_rightSlope hf hcy hyx
    have hpos : 0 < x - y := by linarith
    exact (div_le_iff₀ hpos).mp h
  · simp
  · have h := rightSlope_le_secant hmono hcx hxy
    have hpos : 0 < y - x := by linarith
    have hmul : rightSlope f x * (y - x) ≤ f y - f x := (le_div_iff₀ hpos).mp h
    linarith

private lemma rightSlope_mono {f : ℝ → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ (Set.Ici c) f) (hmono : MonotoneOn f (Set.Ici c)) :
    MonotoneOn (rightSlope f) (Set.Ici c) := by
  intro x₁ hx₁ x₂ hx₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (rightSlope_le_secant hmono hx₁ hlt).trans (secant_le_rightSlope hf hx₁ hlt)

/-- **General Karamata / Hardy–Littlewood–Pólya Majorization on `[c, ∞)`:**
If `f : ℝ → ℝ` is convex and monotone non-decreasing on `[c, ∞)`, `a, b : ℕ → ℝ` satisfy
`c ≤ a k`, `c ≤ b k`, `a` is antitone, and `∑_{k < m} a_k ≤ ∑_{k < m} b_k` for all `m ≤ N`,
then `∑_{k < N} f(a_k) ≤ ∑_{k < N} f(b_k)`. -/
theorem sum_comp_le_of_submajorizes_Ici {f : ℝ → ℝ} {c : ℝ} {a b : ℕ → ℝ} {N : ℕ}
    (hf : ConvexOn ℝ (Set.Ici c) f) (hmono : MonotoneOn f (Set.Ici c))
    (ha_ge : ∀ k, c ≤ a k) (hb_ge : ∀ k, c ≤ b k) (ha_anti : Antitone a)
    (hmaj : ∀ m ≤ N, ∑ k ∈ Finset.range m, a k ≤ ∑ k ∈ Finset.range m, b k) :
    ∑ k ∈ Finset.range N, f (a k) ≤ ∑ k ∈ Finset.range N, f (b k) := by
  have hsub : ∑ k ∈ Finset.range N, f (a k) - ∑ k ∈ Finset.range N, f (b k) ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun k _ =>
      sub_le_rightSlope_mul_sub hf hmono (ha_ge k) (hb_ge k)).trans ?_
    refine sum_mul_nonpos_of_antitone (d := fun k => a k - b k) (fun k => rightSlope f (a k))
      (fun k => rightSlope_nonneg hmono (ha_ge k))
      (fun i j hij => rightSlope_mono hf hmono (ha_ge j) (ha_ge i) (ha_anti hij))
      (fun m hm => by rw [Finset.sum_sub_distrib]; exact sub_nonpos.mpr (hmaj m hm))
  linarith

/-- **General Karamata Majorization on `[0, ∞)`** (`c = 0` specialization). -/
theorem sum_comp_le_of_submajorizes {f : ℝ → ℝ} {a b : ℕ → ℝ} {N : ℕ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hmono : MonotoneOn f (Set.Ici 0))
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k) (ha_anti : Antitone a)
    (hmaj : ∀ m ≤ N, ∑ k ∈ Finset.range m, a k ≤ ∑ k ∈ Finset.range m, b k) :
    ∑ k ∈ Finset.range N, f (a k) ≤ ∑ k ∈ Finset.range N, f (b k) :=
  sum_comp_le_of_submajorizes_Ici hf hmono ha_nn hb_nn ha_anti hmaj

/-- **Fan Dominance Principle (General Convex Increasing Symmetric Gauges):**
If `F_k(A) ≤ F_k(B)` for all `k ≤ card n`, then `∑_j f(σ_j(A)) ≤ ∑_j f(σ_j(B))` for every
convex non-decreasing function `f` on `[0, ∞)`. -/
theorem fan_dominance_convex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n ℂ}
    (hfan : ∀ k ≤ Fintype.card n, matrixKyFanNorm A k ≤ matrixKyFanNorm B k)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hmono : MonotoneOn f (Set.Ici 0)) :
    ∑ k : Fin (Fintype.card n), f (matrixSingularValue A k.1) ≤
      ∑ k : Fin (Fintype.card n), f (matrixSingularValue B k.1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (matrixSingularValue A k)),
    Fin.sum_univ_eq_sum_range (fun k => f (matrixSingularValue B k))]
  exact sum_comp_le_of_submajorizes hf hmono
    (matrixSingularValue_nonneg A) (matrixSingularValue_nonneg B)
    (antitone_matrixSingularValue A) hfan

/-- **Fan Dominance Principle for Schatten `S_p` Powers (`p ≥ 1`):**
If `F_k(A) ≤ F_k(B)` for all `k ≤ card n`, then `‖A‖_{S_p}^p ≤ ‖B‖_{S_p}^p` for all `p ≥ 1`. -/
theorem fan_dominance_schatten_rpow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n ℂ}
    (hfan : ∀ k ≤ Fintype.card n, matrixKyFanNorm A k ≤ matrixKyFanNorm B k)
    {p : ℝ} (hp : 1 ≤ p) :
    matrixSchattenNorm p A ^ p ≤ matrixSchattenNorm p B ^ p := by
  have hp0 : 0 < p := by linarith
  rw [matrixSchattenNorm_rpow_eq_sum hp0 A, matrixSchattenNorm_rpow_eq_sum hp0 B,
    Fin.sum_univ_eq_sum_range (fun k => matrixSingularValue A k ^ p),
    Fin.sum_univ_eq_sum_range (fun k => matrixSingularValue B k ^ p)]
  exact sum_rpow_le_of_submajorizes hp (matrixSingularValue_nonneg A)
    (matrixSingularValue_nonneg B) (antitone_matrixSingularValue A) hfan

/-- **Fan Dominance Principle for Schatten `S_p` Norms (`p ≥ 1`):**
If `F_k(A) ≤ F_k(B)` for all `k ≤ card n`, then `‖A‖_{S_p} ≤ ‖B‖_{S_p}` for all `p ≥ 1`. -/
theorem fan_dominance_schatten {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n ℂ}
    (hfan : ∀ k ≤ Fintype.card n, matrixKyFanNorm A k ≤ matrixKyFanNorm B k)
    {p : ℝ} (hp : 1 ≤ p) :
    matrixSchattenNorm p A ≤ matrixSchattenNorm p B := by
  have hp0 : 0 < p := by linarith
  have hpow := fan_dominance_schatten_rpow hfan hp
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (matrixSchattenNorm_nonneg p A) p) hpow
    (inv_nonneg.mpr hp0.le)
  rwa [← Real.rpow_mul (matrixSchattenNorm_nonneg p A),
    ← Real.rpow_mul (matrixSchattenNorm_nonneg p B),
    mul_inv_cancel₀ hp0.ne', Real.rpow_one, Real.rpow_one] at h

end KaramataAndFanDominance

/-! ## Hermitian Ky Fan Trace Maximum Principle (via `RHLinalg.vonNeumann_trace_ineq`) -/

section HermitianKyFanTrace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every eigenvalue of a Hermitian idempotent matrix `P` (`Pᴴ = P`, `P * P = P`) is `0` or `1`. -/
theorem eigenvalues₀_eq_zero_or_one_of_isProj {P : Matrix n n ℂ}
    (hP : P.IsHermitian) (hPid : P * P = P) (k : Fin (Fintype.card n)) :
    hP.eigenvalues₀ k = 0 ∨ hP.eigenvalues₀ k = 1 := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : hP.eigenvalues (e k) = hP.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  set v := hP.eigenvectorBasis (e k)
  have hPv : P *ᵥ v.ofLp = (hP.eigenvalues₀ k : ℂ) • v.ofLp := by
    rw [← hev]; exact hP.mulVec_eigenvectorBasis (e k)
  have hP2v : (P * P) *ᵥ v.ofLp = ((hP.eigenvalues₀ k ^ 2 : ℝ) : ℂ) • v.ofLp := by
    rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_smul, hPv, smul_smul]
    congr 1; push_cast; ring
  rw [hPid, hPv] at hP2v
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have h1 : ‖v‖ = 1 := hP.eigenvectorBasis.orthonormal.1 (e k)
    have hv0 : v = 0 := by ext i; exact congrFun h0 i
    simp [hv0] at h1
  have hsc : (hP.eigenvalues₀ k : ℂ) = ((hP.eigenvalues₀ k ^ 2 : ℝ) : ℂ) := by
    by_contra hne
    have hsub : ((hP.eigenvalues₀ k : ℂ) - ((hP.eigenvalues₀ k ^ 2 : ℝ) : ℂ)) • v.ofLp = 0 := by
      rw [sub_smul, hP2v, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hv0
    · exact hne (sub_eq_zero.mp hc)
    · exact hv_ne hv0
  have hreal : hP.eigenvalues₀ k = hP.eigenvalues₀ k ^ 2 := by exact_mod_cast hsc
  have hfac : hP.eigenvalues₀ k * (hP.eigenvalues₀ k - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The sorted eigenvalues of an orthogonal projection `P` with `Re tr(P) = m` are `1` on
`k < m` and `0` on `k ≥ m`. -/
theorem eigenvalues₀_of_isProj {P : Matrix n n ℂ}
    (hP : P.IsHermitian) (hPid : P * P = P) {m : ℕ}
    (htr : (P.trace).re = (m : ℝ)) (k : Fin (Fintype.card n)) :
    hP.eigenvalues₀ k = if k.1 < m then 1 else 0 := by
  have h01 : ∀ j, hP.eigenvalues₀ j = 0 ∨ hP.eigenvalues₀ j = 1 :=
    eigenvalues₀_eq_zero_or_one_of_isProj hP hPid
  have hsum : ∑ j : Fin (Fintype.card n), hP.eigenvalues₀ j = (m : ℝ) := by
    have h1 : P.trace = ∑ j : n, (hP.eigenvalues j : ℂ) := hP.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re h1
    rw [htr, Complex.re_sum] at hre
    have h2 : (∑ j : n, ((hP.eigenvalues j : ℂ)).re) = ∑ j : n, hP.eigenvalues j := by
      refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    rw [h2] at hre
    let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
    have h3 : ∑ j : Fin (Fintype.card n), hP.eigenvalues₀ j = ∑ j : n, hP.eigenvalues j := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.IsHermitian.eigenvalues, e]
    linarith
  let S : Finset (Fin (Fintype.card n)) := Finset.univ.filter (fun j => hP.eigenvalues₀ j = 1)
  have hcard : S.card = m := by
    have hs1 : ∑ j : Fin (Fintype.card n), hP.eigenvalues₀ j = (S.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => hP.eigenvalues₀ j = 1)]
      have hzeros : ∑ j ∈ Finset.univ.filter (fun j => ¬ hP.eigenvalues₀ j = 1),
          hP.eigenvalues₀ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rcases h01 j with h0 | h1
          · exact h0
          · exact absurd h1 (Finset.mem_filter.mp hj).2
      have hones : ∑ j ∈ S, hP.eigenvalues₀ j = (S.card : ℝ) := by
        have hcongr : ∑ j ∈ S, hP.eigenvalues₀ j = ∑ _j ∈ S, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hzeros, add_zero]
      exact hones
    exact_mod_cast (hs1.symm.trans hsum)
  have hanti : Antitone hP.eigenvalues₀ := hP.eigenvalues₀_antitone
  have hS_eq : ∀ j : Fin (Fintype.card n), j ∈ S ↔ j.1 < m := by
    intro j
    constructor
    · intro hj
      have hsub : Finset.univ.filter (fun i : Fin (Fintype.card n) => i.1 ≤ j.1) ⊆ S := by
        intro i hi
        have hij : i ≤ j := Fin.le_def.mpr (Finset.mem_filter.mp hi).2
        have h1 : hP.eigenvalues₀ j = 1 := (Finset.mem_filter.mp hj).2
        have hge : 1 ≤ hP.eigenvalues₀ i := h1 ▸ hanti hij
        rcases h01 i with h0 | h1i
        · linarith
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1i⟩
      have hle_card := Finset.card_le_card hsub
      have hleft_card : (Finset.univ.filter (fun i : Fin (Fintype.card n) => i.1 ≤ j.1)).card =
          j.1 + 1 := by
        have hbij : (Finset.univ.filter (fun i : Fin (Fintype.card n) => i.1 ≤ j.1)).card =
            (Finset.range (j.1 + 1)).card := by
          refine Finset.card_bij (fun i _ => i.1)
            (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
            (fun _ _ _ _ h => Fin.ext h)
            (fun a ha => ⟨⟨a, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) j.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)⟩,
              rfl⟩)
        rw [hbij, Finset.card_range]
      omega
    · intro hjm
      by_contra hjS
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin (Fintype.card n) => i.1 < j.1) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        push Not at hge
        have hji : j ≤ i := Fin.le_def.mpr hge
        have h1 : hP.eigenvalues₀ i = 1 := (Finset.mem_filter.mp hi).2
        have hj1 : 1 ≤ hP.eigenvalues₀ j := h1 ▸ hanti hji
        rcases h01 j with h0 | h1j
        · linarith
        · exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1j⟩)
      have hle_card := Finset.card_le_card hsub
      have hright_card : (Finset.univ.filter (fun i : Fin (Fintype.card n) => i.1 < j.1)).card =
          j.1 := by
        have hbij : (Finset.univ.filter (fun i : Fin (Fintype.card n) => i.1 < j.1)).card =
            (Finset.range j.1).card := by
          refine Finset.card_bij (fun i _ => i.1)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun a ha => ⟨⟨a, lt_trans (Finset.mem_range.mp ha) j.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      omega
  by_cases hkm : k.1 < m
  · rw [ite_eq_left hkm]
    exact (Finset.mem_filter.mp ((hS_eq k).mpr hkm)).2
  · rw [ite_eq_right hkm]
    rcases h01 k with h0 | h1
    · exact h0
    · exact absurd ((hS_eq k).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) hkm

/-- **Hermitian Ky Fan Trace Maximum Principle:**
For any Hermitian `H : Matrix n n ℂ` and any orthogonal projection `P` with `Re tr(P) = m`,
`Re tr(P H) ≤ ∑_{k < m} λ_k(H)`. -/
theorem re_trace_proj_mul_le_sum_eigenvalues₀ {P H : Matrix n n ℂ}
    (hP : P.IsHermitian) (hPid : P * P = P) {m : ℕ} (htr : (P.trace).re = (m : ℝ))
    (hH : H.IsHermitian) :
    ((P * H).trace).re ≤ ∑ k : Fin (Fintype.card n), if k.1 < m then hH.eigenvalues₀ k else 0 := by
  have hvn := RHLinalg.vonNeumann_trace_ineq hP hH
  calc ((P * H).trace).re
      ≤ ∑ k : Fin (Fintype.card n), hP.eigenvalues₀ k * hH.eigenvalues₀ k := hvn
    _ = ∑ k : Fin (Fintype.card n), if k.1 < m then hH.eigenvalues₀ k else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [eigenvalues₀_of_isProj hP hPid htr k]
        split_ifs <;> simp

end HermitianKyFanTrace

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Fan Dominance (`fan_dominance_schatten`) on `diag(2, 2)` vs `diag(3, 1)`
certifies `‖diag(2, 2)‖_{S_3} ≤ ‖diag(3, 1)‖_{S_3}` from `F_k(diag(2, 2)) ≤ F_k(diag(3, 1))`
for all `k ≤ 2`, plus Ky Fan subadditivity on non-commuting `2×2` matrices. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 1]
    A * B ≠ B * A ∧
      matrixKyFanNorm (A + B) 2 ≤ matrixKyFanNorm A 2 + matrixKyFanNorm B 2 ∧
      matrixSchattenNorm 3 (Matrix.diagonal (![(2 : ℂ), 2])) ≤
        matrixSchattenNorm 3 (Matrix.diagonal (![(3 : ℂ), 1])) := by
  intro A B
  refine ⟨?_, matrixKyFanNorm_add_le A B 2, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · let D1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(2 : ℂ), 2])
    let D2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(3 : ℂ), 1])
    refine fan_dominance_schatten (A := D1) (B := D2) ?_ (by norm_num)
    intro k hk
    have hk' : k ≤ 2 := by simpa using hk
    have hD1_norm : ‖matToCLM D1‖ ≤ 2 := by
      have hsc : matToCLM D1 = (2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
        ext x i; fin_cases i <;> simp [D1, matToCLM_apply, Matrix.mulVec_diagonal]
      rw [hsc, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)).trans_eq (mul_one _)
    have hD2_norm : 3 ≤ ‖matToCLM D2‖ := by
      let e0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
      have hle := (matToCLM D2).le_opNorm e0
      have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
      have hact : matToCLM D2 e0 = (3 : ℂ) • e0 := by
        ext i; fin_cases i <;> simp [D2, e0, matToCLM_apply, Matrix.mulVec_diagonal,
          EuclideanSpace.basisFun_apply]
      rw [hact, norm_smul, he0, mul_one, mul_one, show ‖(3 : ℂ)‖ = 3 by norm_num] at hle
      exact hle
    interval_cases k
    · simp [matrixKyFanNorm_eq_sum]
    · simp only [matrixKyFanNorm_eq_sum, Finset.sum_range_one, matrixSingularValue_zero_eq_opNorm]
      linarith
    · have hkf1 : matrixKyFanNorm D1 2 = matrixSchattenNorm 1 D1 ^ (1 : ℝ) := by
        rw [matrixKyFanNorm_eq_sum, matrixSchattenNorm_rpow_eq_sum zero_lt_one]
        simp only [Real.rpow_one]
        rw [Fin.sum_univ_eq_sum_range (f := fun j => matrixSingularValue D1 j)]
        simp
      have hkf2 : matrixKyFanNorm D2 2 = matrixSchattenNorm 1 D2 ^ (1 : ℝ) := by
        rw [matrixKyFanNorm_eq_sum, matrixSchattenNorm_rpow_eq_sum zero_lt_one]
        simp only [Real.rpow_one]
        rw [Fin.sum_univ_eq_sum_range (f := fun j => matrixSingularValue D2 j)]
        simp
      rw [hkf1, hkf2, matrixSchattenNorm_rpow_diagonal zero_lt_one,
        matrixSchattenNorm_rpow_diagonal zero_lt_one]
      simp [Fin.sum_univ_two]
      norm_num

end MatrixInequalities.LibF
