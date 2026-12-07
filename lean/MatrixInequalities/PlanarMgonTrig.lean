import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MatrixInequalities.MultinomialCore

/-!
# Planar `m`-gon POVM & Alternating Phase Trigonometric Sums 

Supporting submodule for `PlanarMgonMultinomialClosure`: constructs the regular planar
`m`-gon `2 × 2` rank-1 PSD partition of unity `mgonMatrix m r` (`∑ A_r = I`) and proves
the exact quartic trace, ordered-tuple cardinality, and alternating phase-sum identities.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

section PlanarMgonPOVM

lemma mgonRoot_mul_star (m : ℕ) : star (mgonRoot m) * mgonRoot m = 1 := by
  unfold mgonRoot
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I / ↑m) +
      2 * ↑Real.pi * Complex.I / ↑m = 0 := by
    rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
    ring
  rw [harg, Complex.exp_zero]

lemma mgonRoot_pow_m (m : ℕ) (hm : 0 < m) : mgonRoot m ^ m = 1 := by
  unfold mgonRoot
  rw [← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : (m : ℂ) * (2 * ↑Real.pi * Complex.I / (m : ℂ)) = 2 * ↑Real.pi * Complex.I := by
    field_simp [hm0]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma mgonRoot_ne_one {m : ℕ} (hm : 3 ≤ m) : mgonRoot m ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  unfold mgonRoot at hre
  have harg : 2 * ↑Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.one_re] at hre
  have hcos_lt : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
    have hsin : Real.sin (Real.pi / (m : ℝ)) ≠ 0 := by
      have h1 : 0 < Real.pi / (m : ℝ) := by positivity
      have h2 : Real.pi / (m : ℝ) < Real.pi := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m)]
        have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
        nlinarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    have hdouble : Real.cos (2 * Real.pi / (m : ℝ)) = 1 - 2 * Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
      have : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
      rw [this, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (Real.pi / (m : ℝ))]
    nlinarith [sq_pos_of_ne_zero hsin]
  linarith

lemma mgonPhase_mul_star (m : ℕ) (r : Fin m) :
    star (mgonPhase m r) * mgonPhase m r = 1 := by
  unfold mgonPhase
  rw [star_pow, ← mul_pow, mgonRoot_mul_star, one_pow]

lemma mgonPhase_star_mul (m : ℕ) (r : Fin m) :
    mgonPhase m r * star (mgonPhase m r) = 1 := by
  rw [mul_comm, mgonPhase_mul_star]

lemma sum_mgonPhase_eq_zero {m : ℕ} (hm : 3 ≤ m) :
    ∑ r : Fin m, mgonPhase m r = 0 := by
  have hrew : ∑ r : Fin m, mgonPhase m r = ∑ k ∈ Finset.range m, mgonRoot m ^ k := by
    unfold mgonPhase
    rw [Fin.sum_univ_eq_sum_range (fun k => mgonRoot m ^ k) m]
  rw [hrew]
  have hgeom := geom_sum_mul (mgonRoot m) m
  rw [mgonRoot_pow_m m (by omega), sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (mgonRoot_ne_one hm))

lemma sum_star_mgonPhase_eq_zero {m : ℕ} (hm : 3 ≤ m) :
    ∑ r : Fin m, star (mgonPhase m r) = 0 := by
  rw [← star_sum, sum_mgonPhase_eq_zero hm, star_zero]

/-- Every effect of the regular planar `m`-gon POVM is positive semidefinite. -/
theorem mgonMatrix_posSemidef {m : ℕ} (r : Fin m) : (mgonMatrix m r).PosSemidef := by
  have hsm : mgonMatrix m r =
      ((1 : ℝ) / (m : ℝ)) •
        (!![(1 : ℂ), star (mgonPhase m r); 0, 0]ᴴ * !![(1 : ℂ), star (mgonPhase m r); 0, 0]) := by
    have hmul : mgonPhase m r * (starRingEnd ℂ) (mgonPhase m r) = 1 := by
      simpa only [Complex.star_def] using mgonPhase_star_mul m r
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mgonMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.real_smul, hmul]
  rw [hsm]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by positivity)

/-- The regular planar `m`-gon POVM effects resolve the identity: `∑ r, A_r = I₂` (`m ≥ 3`). -/
theorem sum_mgonMatrix_eq_one {m : ℕ} (hm : 3 ≤ m) :
    ∑ r : Fin m, mgonMatrix m r = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_star : ∑ r : Fin m, (starRingEnd ℂ) (mgonPhase m r) = 0 := by
    simpa only [Complex.star_def] using sum_star_mgonPhase_eq_zero hm
  ext i j
  simp only [Matrix.sum_apply, mgonMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  fin_cases i <;> fin_cases j
  · simp [hm0]
  · simp [hsum_star]
  · simp [sum_mgonPhase_eq_zero hm]
  · simp [hm0]

/-- Exact trace of a 4-fold product of planar `m`-gon matrices. -/
lemma re_trace_mgonMatrix_quad {m : ℕ} (hm : 3 ≤ m) (a b c d : Fin m) :
    ((mgonMatrix m a * mgonMatrix m b * mgonMatrix m c * mgonMatrix m d).trace).re =
      (1 / (m : ℝ) ^ 4) *
        (2
          + 2 * (star (mgonPhase m a) * mgonPhase m b).re
          + 2 * (star (mgonPhase m b) * mgonPhase m c).re
          + 2 * (star (mgonPhase m c) * mgonPhase m d).re
          + 2 * (star (mgonPhase m d) * mgonPhase m a).re
          + 2 * (star (mgonPhase m a) * mgonPhase m c).re
          + 2 * (star (mgonPhase m b) * mgonPhase m d).re
          + 2 * (star (mgonPhase m a) * mgonPhase m b *
              star (mgonPhase m c) * mgonPhase m d).re) := by
  set za := mgonPhase m a; set zb := mgonPhase m b
  set zc := mgonPhase m c; set zd := mgonPhase m d
  have hza : star za * za = 1 := mgonPhase_mul_star m a
  have hzb : star zb * zb = 1 := mgonPhase_mul_star m b
  have hzc : star zc * zc = 1 := mgonPhase_mul_star m c
  have hzd : star zd * zd = 1 := mgonPhase_mul_star m d
  have htr : (mgonMatrix m a * mgonMatrix m b * mgonMatrix m c * mgonMatrix m d).trace =
      ((1 / (m : ℝ) ^ 4 : ℝ) : ℂ) *
        ((1 + star za * zb) * (1 + star zb * zc) * (1 + star zc * zd) * (1 + star zd * za)) := by
    have hsm : mgonMatrix m a * mgonMatrix m b * mgonMatrix m c * mgonMatrix m d =
        ((1 / (m : ℝ) ^ 4 : ℝ) : ℂ) •
          (!![(1 : ℂ), star za; za, 1] * !![(1 : ℂ), star zb; zb, 1] *
           !![(1 : ℂ), star zc; zc, 1] * !![(1 : ℂ), star zd; zd, 1]) := by
      dsimp only [mgonMatrix, za, zb, zc, zd]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; push_cast; ring
    rw [hsm, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hrank1_mul : ∀ (w x y : ℂ), star y * y = 1 →
        !![(1 : ℂ), star x; w, w * star x] * !![(1 : ℂ), star y; y, 1] =
          (1 + star x * y) • !![(1 : ℂ), star y; w, w * star y] := by
      intro w x y hy
      rw [Complex.star_def] at hy
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [show (1 + (starRingEnd ℂ) x * y) * (starRingEnd ℂ) y =
            (starRingEnd ℂ) y + (starRingEnd ℂ) x * ((starRingEnd ℂ) y * y) by ring, hy, mul_one]
      · ring
      · rw [show (1 + (starRingEnd ℂ) x * y) * (w * (starRingEnd ℂ) y) =
            w * (starRingEnd ℂ) y + w * (starRingEnd ℂ) x * ((starRingEnd ℂ) y * y) by ring,
          hy, mul_one]
    have hM0 : !![(1 : ℂ), star za; za, 1] = !![(1 : ℂ), star za; za, za * star za] := by
      have hza' : (starRingEnd ℂ) za * za = 1 := by simpa only [Complex.star_def] using hza
      ext i j; fin_cases i <;> fin_cases j <;> simp
      linear_combination -hza'
    rw [hM0, hrank1_mul za za zb hzb, Matrix.smul_mul, hrank1_mul za zb zc hzc,
      Matrix.smul_mul, Matrix.smul_mul, hrank1_mul za zc zd hzd,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hprod : (1 + star za * zb) * (1 + star zb * zc) * (1 + star zc * zd) * (1 + star zd * za) =
      2 + (star za * zb + za * star zb) + (star zb * zc + zb * star zc) +
        (star zc * zd + zc * star zd) + (star zd * za + zd * star za) +
        (star za * zc + za * star zc) + (star zb * zd + zb * star zd) +
        (star za * zb * star zc * zd + za * star zb * zc * star zd) := by
    set u1 := star za * zb; set u2 := star zb * zc; set u3 := star zc * zd; set u4 := star zd * za
    have h12 : u1 * u2 = star za * zc := by dsimp only [u1, u2]; linear_combination star za * zc * hzb
    have h23 : u2 * u3 = star zb * zd := by dsimp only [u2, u3]; linear_combination star zb * zd * hzc
    have h34 : u3 * u4 = star zc * za := by dsimp only [u3, u4]; linear_combination star zc * za * hzd
    have h41 : u4 * u1 = star zd * zb := by dsimp only [u4, u1]; linear_combination star zd * zb * hza
    have h123 : u1 * u2 * u3 = star za * zd := by rw [h12]; dsimp only [u3]; linear_combination star za * zd * hzc
    have h234 : u2 * u3 * u4 = star zb * za := by rw [h23]; dsimp only [u4]; linear_combination star zb * za * hzd
    have h341 : u3 * u4 * u1 = star zc * zb := by rw [h34]; dsimp only [u1]; linear_combination star zc * zb * hza
    have h412 : u4 * u1 * u2 = star zd * zc := by rw [h41]; dsimp only [u2]; linear_combination star zd * zc * hzb
    have h1234 : u1 * u2 * u3 * u4 = 1 := by rw [h123]; dsimp only [u4]; linear_combination star za * za * hzd + hza
    have h24 : u2 * u4 = za * star zb * zc * star zd := by dsimp only [u2, u4]; ring
    have hexp : (1 + u1) * (1 + u2) * (1 + u3) * (1 + u4) =
        1 + u1 * u2 * u3 * u4 + u1 + u2 * u3 * u4 + u2 + u3 * u4 * u1 + u3 + u4 * u1 * u2 +
        u4 + u1 * u2 * u3 + u1 * u2 + u3 * u4 + u2 * u3 + u4 * u1 + u1 * u3 + u2 * u4 := by ring
    rw [hexp, h1234, h234, h341, h412, h123, h12, h34, h23, h41, h24]
    dsimp only [u1, u2, u3, u4]; ring
  have hre_pair : ∀ (x y : ℂ), (star x * y + x * star y).re = 2 * (star x * y).re := fun x y => by
    have hconj : x * star y = star (star x * y) := by simp [mul_comm]
    rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hre_quad : (star za * zb * star zc * zd + za * star zb * zc * star zd).re =
      2 * (star za * zb * star zc * zd).re := by
    have hconj : za * star zb * zc * star zd = star (star za * zb * star zc * zd) := by
      simp only [star_mul', star_star]
    rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have _ := hm
  rw [htr, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.add_re, Complex.re_ofNat, hre_pair, hre_quad]

lemma sum_pair_re_mgon {m : ℕ} (hm : 3 ≤ m) :
    ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      (star (mgonPhase m p.1) * mgonPhase m p.2).re = -(m : ℝ) / 2 := by
  have hall : ∑ p : Fin m × Fin m, (star (mgonPhase m p.1) * mgonPhase m p.2).re = 0 := by
    rw [Fintype.sum_prod_type]
    have hsum : (∑ a : Fin m, ∑ b : Fin m, star (mgonPhase m a) * mgonPhase m b) = 0 := by
      simp_rw [← Finset.mul_sum, sum_mgonPhase_eq_zero hm, mul_zero, Finset.sum_const_zero]
    have := congrArg Complex.re hsum
    simpa [Complex.re_sum] using this
  have hdiag : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2),
      (star (mgonPhase m p.1) * mgonPhase m p.2).re = (m : ℝ) := by
    have hbij : (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2) =
        Finset.univ.image (fun a : Fin m => (a, a)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    simp only [mgonPhase_mul_star, Complex.one_re, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hgt : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1),
      (star (mgonPhase m p.1) * mgonPhase m p.2).re =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        (star (mgonPhase m p.1) * mgonPhase m p.2).re := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq, rfl⟩)
      fun p _ => ?_
    have hconj : star (mgonPhase m p.1) * mgonPhase m p.2 =
        star (star (mgonPhase m p.2) * mgonPhase m p.1) := by simp [mul_comm]
    rw [hconj, Complex.star_def, Complex.conj_re]
  have hpart : ∑ p : Fin m × Fin m, (star (mgonPhase m p.1) * mgonPhase m p.2).re =
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
          (star (mgonPhase m p.1) * mgonPhase m p.2).re) +
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2),
          (star (mgonPhase m p.1) * mgonPhase m p.2).re) +
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1),
          (star (mgonPhase m p.1) * mgonPhase m p.2).re) := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h <;> omega
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega
  linarith

lemma card_lt2 (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card =
      Nat.choose m 2 := by
  have hbij : ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m)))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩)
      (fun p1 hp1 p2 hp2 h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin m)) := h ▸ Finset.mem_insert_self _ _
        have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin m)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hp1.ne
        · exact Prod.ext h1 h2
        · omega
        · exact absurd (h1.trans h2.symm) hp1.ne)
      (fun s hs => by
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [h], rfl⟩
        · exact ⟨(b, a), by simp [h], Finset.pair_comm b a⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact sum `∑_{k < m} k ζ_m^k = m / (ζ_m - 1)` for `m ≥ 3`. -/
lemma sum_nat_mul_mgonRoot_pow {m : ℕ} (hm : 3 ≤ m) :
    ∑ k ∈ Finset.range m, (k : ℂ) * mgonRoot m ^ k = (m : ℂ) / (mgonRoot m - 1) := by
  set z := mgonRoot m
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (mgonRoot_ne_one hm)
  have hzm : z ^ m = 1 := mgonRoot_pow_m m (by omega)
  have hsum0 : ∑ k ∈ Finset.range m, z ^ k = 0 := by
    have h := sum_mgonPhase_eq_zero hm
    unfold mgonPhase at h
    rwa [Fin.sum_univ_eq_sum_range (fun k => mgonRoot m ^ k) m] at h
  rw [eq_div_iff hz1]
  have hid : (∑ k ∈ Finset.range m, (k : ℂ) * z ^ k) * (z - 1) =
      (m : ℂ) * z ^ m - ∑ k ∈ Finset.range m, z ^ (k + 1) := by
    have hshift : ∑ k ∈ Finset.range m, (k : ℂ) * z ^ (k + 1) =
        ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℂ) * z ^ (j + 1) -
          ∑ j ∈ Finset.range m, z ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
    have htele : ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℂ) * z ^ (j + 1) -
        ∑ k ∈ Finset.range m, (k : ℂ) * z ^ k = (m : ℂ) * z ^ m := by
      have h1 := Finset.sum_range_sub (fun k : ℕ => (k : ℂ) * z ^ k) m
      simpa using h1
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hpow : ∑ x ∈ Finset.range m, (x : ℂ) * z ^ x * z =
        ∑ x ∈ Finset.range m, (x : ℂ) * z ^ (x + 1) := by
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
    rw [hpow, hshift]
    linear_combination htele
  have hsum1 : ∑ k ∈ Finset.range m, z ^ (k + 1) = 0 := by
    have : ∑ k ∈ Finset.range m, z ^ (k + 1) = z * ∑ k ∈ Finset.range m, z ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [this, hsum0, mul_zero]
  rw [hid, hzm, hsum1, mul_one, sub_zero]

/-- Exact evaluation of the quadruple alternating phase sum for `m ≥ 3`:
`24 * ∑_{a < b < c < d} Re(z̄_a z_b z̄_c z_d) = 6 m (m - 1) - 3 m² / sin²(π / m)`. -/
lemma sum_quad_alt_phase_mgon {m : ℕ} (hm : 3 ≤ m) :
    24 * ∑ q ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
      (star (mgonPhase m q.1) * mgonPhase m q.2.1 *
        star (mgonPhase m q.2.2.1) * mgonPhase m q.2.2.2).re =
      6 * (m : ℝ) * ((m : ℝ) - 1) - 3 * (m : ℝ) ^ 2 / Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
  set z := mgonRoot m
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (mgonRoot_ne_one hm)
  have hsz1 : star z - 1 ≠ 0 := by
    intro h
    have := congrArg star h
    simp only [star_sub, star_star, star_one, star_zero] at this
    exact hz1 this
  have hzz : star z * z = 1 := mgonRoot_mul_star m
  have hsin_ne : Real.sin (Real.pi / (m : ℝ)) ≠ 0 := by
    have h1 : 0 < Real.pi / (m : ℝ) := by positivity
    have h2 : Real.pi / (m : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m)]
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
  have hz_re : z.re = 1 - 2 * Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
    have harg : 2 * ↑Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change (Complex.exp (2 * ↑Real.pi * Complex.I / (m : ℂ))).re = _
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
    rw [this, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (Real.pi / (m : ℝ))]
  have hdenom : (star z - 1) * (z - 1) = ((4 * Real.sin (Real.pi / (m : ℝ)) ^ 2 : ℝ) : ℂ) := by
    have h1 : (star z - 1) * (z - 1) = 2 - (z + star z) := by linear_combination hzz
    have h2 : z + star z = ((2 * z.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
    rw [h1, h2, hz_re]; push_cast; ring
  -- Factor the 4-tuple sum by middle cut `b < c`:
  have hfactor :
      ∑ q ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
        (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
        (star (mgonPhase m q.1) * mgonPhase m q.2.1 *
          star (mgonPhase m q.2.2.1) * mgonPhase m q.2.2.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ((∑ a ∈ Finset.univ.filter (fun a : Fin m => a < p.1), star (mgonPhase m a)) *
          mgonPhase m p.1) *
        (star (mgonPhase m p.2) *
          (∑ d ∈ Finset.univ.filter (fun d : Fin m => p.2 < d), mgonPhase m d)) := by
    have hinner : ∀ p : Fin m × Fin m,
        ((∑ a ∈ Finset.univ.filter (fun a : Fin m => a < p.1), star (mgonPhase m a)) *
          mgonPhase m p.1) *
        (star (mgonPhase m p.2) *
          (∑ d ∈ Finset.univ.filter (fun d : Fin m => p.2 < d), mgonPhase m d)) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => a < p.1),
          ∑ d ∈ Finset.univ.filter (fun d : Fin m => p.2 < d),
            star (mgonPhase m a) * mgonPhase m p.1 * star (mgonPhase m p.2) * mgonPhase m d := by
      intro p
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨⟨(q.2.1, q.2.2.1), q.1⟩, q.2.2.2⟩)
      (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [hq.1, hq.2.1, hq.2.2])
      (fun q1 _ q2 _ h => by
        rcases q1 with ⟨a1, b1, c1, d1⟩; rcases q2 with ⟨a2, b2, c2, d2⟩; simp_all)
      (fun s hs => by
        rcases s with ⟨⟨⟨b, c⟩, a⟩, d⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨(a, b, c, d), by simp [hs.1.1, hs.1.2, hs.2], rfl⟩)
      (fun _ _ => rfl)
  -- Evaluate the geometric partial sums for `a < b` and `d > c`
  have hpref : ∀ b : Fin m,
      (∑ a ∈ Finset.univ.filter (fun a : Fin m => a < b), star (mgonPhase m a)) * mgonPhase m b =
        (1 - mgonPhase m b) / (star z - 1) := by
    intro b
    have hsum : ∑ a ∈ Finset.univ.filter (fun a : Fin m => a < b), star (mgonPhase m a) =
        ∑ k ∈ Finset.range b.1, (star z) ^ k := by
      refine Finset.sum_bij (fun a _ => a.1)
        (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact Finset.mem_range.mpr ha)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) b.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩, rfl⟩)
        (fun a _ => by simp [mgonPhase, z, star_pow])
    rw [hsum, eq_div_iff hsz1]
    have hg := geom_sum_mul (star z) b.1
    have hmul : (star z ^ b.1 - 1) * mgonPhase m b = 1 - mgonPhase m b := by
      rw [sub_mul, one_mul, ← star_pow]
      change star (mgonPhase m b) * mgonPhase m b - mgonPhase m b = 1 - mgonPhase m b
      rw [mgonPhase_mul_star]
    calc (∑ k ∈ Finset.range b.1, star z ^ k) * mgonPhase m b * (star z - 1)
        = ((∑ k ∈ Finset.range b.1, star z ^ k) * (star z - 1)) * mgonPhase m b := by ring
      _ = (star z ^ b.1 - 1) * mgonPhase m b := by rw [hg]
      _ = 1 - mgonPhase m b := hmul
  have hsuff : ∀ c : Fin m,
      star (mgonPhase m c) *
          (∑ d ∈ Finset.univ.filter (fun d : Fin m => c < d), mgonPhase m d) =
        (star (mgonPhase m c) - z) / (z - 1) := by
    intro c
    have hcomp : ∑ d ∈ Finset.univ.filter (fun d : Fin m => c < d), mgonPhase m d =
        -(∑ d ∈ Finset.univ.filter (fun d : Fin m => d ≤ c), mgonPhase m d) := by
      have htot := sum_mgonPhase_eq_zero hm
      have hsplit : ∑ d : Fin m, mgonPhase m d =
          (∑ d ∈ Finset.univ.filter (fun d : Fin m => c < d), mgonPhase m d) +
          (∑ d ∈ Finset.univ.filter (fun d : Fin m => d ≤ c), mgonPhase m d) := by
        rw [← Finset.sum_union]
        · congr 1; ext d; simp [lt_or_ge]
        · rw [Finset.disjoint_left]; intro d h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [htot] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit.symm
    have hsum : ∑ d ∈ Finset.univ.filter (fun d : Fin m => d ≤ c), mgonPhase m d =
        ∑ k ∈ Finset.range (c.1 + 1), z ^ k := by
      refine Finset.sum_bij (fun d _ => d.1)
        (fun d hd => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; have := Finset.mem_range.mp hk; omega)⟩, rfl⟩)
        (fun d _ => rfl)
    rw [hcomp, hsum, eq_div_iff hz1]
    have hg := geom_sum_mul z (c.1 + 1)
    have hmul : star (mgonPhase m c) * (-(z ^ (c.1 + 1) - 1)) = star (mgonPhase m c) - z := by
      have hpow : star (mgonPhase m c) * z ^ (c.1 + 1) = z := by
        rw [pow_succ, ← mul_assoc]
        change (star (mgonPhase m c) * mgonPhase m c) * z = z
        rw [mgonPhase_mul_star, one_mul]
      linear_combination -hpow
    calc star (mgonPhase m c) * -(∑ k ∈ Finset.range (c.1 + 1), z ^ k) * (z - 1)
        = star (mgonPhase m c) * -((∑ k ∈ Finset.range (c.1 + 1), z ^ k) * (z - 1)) := by ring
      _ = star (mgonPhase m c) * -(z ^ (c.1 + 1) - 1) := by rw [hg]
      _ = star (mgonPhase m c) - z := hmul
  -- Combine into the pair sum over `b < c`:
  have hpair_sum :
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ((1 - mgonPhase m p.1) * (star (mgonPhase m p.2) - z)) =
      (∑ c : Fin m, (c.1 : ℂ) * star (mgonPhase m c)) +
      z * (∑ b : Fin m, ((m - 1 - b.1 : ℕ) : ℂ) * mgonPhase m b) -
      ((Nat.choose m 2 : ℕ) : ℂ) * z -
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        mgonPhase m p.1 * star (mgonPhase m p.2)) := by
    have hexp : ∀ p : Fin m × Fin m,
        (1 - mgonPhase m p.1) * (star (mgonPhase m p.2) - z) =
          star (mgonPhase m p.2) + z * mgonPhase m p.1 - z -
            mgonPhase m p.1 * star (mgonPhase m p.2) := fun p => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hT1 : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        star (mgonPhase m p.2) = ∑ c : Fin m, (c.1 : ℂ) * star (mgonPhase m c) := by
      have hre : ∑ c : Fin m, (c.1 : ℂ) * star (mgonPhase m c) =
          ∑ c : Fin m, ∑ _b ∈ Finset.univ.filter (fun b : Fin m => b < c), star (mgonPhase m c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun b : Fin m => b < c)).card = c.1 := by
          refine (Finset.card_bij (fun (b : Fin m) _ => b.1)
            (fun (b : Fin m) hb => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hb).2))
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) c.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩, rfl⟩)).trans (Finset.card_range c.1)
        exact_mod_cast hcard.symm
      rw [hre, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp])
        (fun p1 _ p2 _ h => Prod.ext (by simpa using congrArg Sigma.snd h) (by simpa using congrArg Sigma.fst h))
        (fun s hs => by
          rcases s with ⟨c, b⟩
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact ⟨(b, c), by simp [hs], rfl⟩)
        (fun _ _ => rfl)
    have hT2 : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        z * mgonPhase m p.1 = z * ∑ b : Fin m, ((m - 1 - b.1 : ℕ) : ℂ) * mgonPhase m b := by
      rw [← Finset.mul_sum]
      congr 1
      have hre : ∑ b : Fin m, ((m - 1 - b.1 : ℕ) : ℂ) * mgonPhase m b =
          ∑ b : Fin m, ∑ _c ∈ Finset.univ.filter (fun c : Fin m => b < c), mgonPhase m b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun c : Fin m => b < c)).card = m - 1 - b.1 := by
          refine (Finset.card_bij (fun c _ => c.1 - (b.1 + 1))
            (fun c hc => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact Finset.mem_range.mpr (by omega))
            (fun c1 hc1 c2 hc2 h => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
              exact Fin.ext (by omega))
            (fun k hk => by
              have hkr := Finset.mem_range.mp hk
              exact ⟨⟨b.1 + 1 + k, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩,
                by dsimp; omega⟩)).trans
            (Finset.card_range (m - 1 - b.1))
        exact_mod_cast hcard.symm
      rw [hre, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩)
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp])
        (fun p1 _ p2 _ h => Prod.ext (by simpa using congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
        (fun s hs => by
          rcases s with ⟨b, c⟩
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact ⟨(b, c), by simp [hs], rfl⟩)
        (fun _ _ => rfl)
    have hT3 : ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), z =
        ((Nat.choose m 2 : ℕ) : ℂ) * z := by
      rw [Finset.sum_const, card_lt2, nsmul_eq_mul]
    rw [hT1, hT2, hT3]
  -- Evaluate the real part of the numerator
  have hS_lin : ∑ b : Fin m, (b.1 : ℂ) * mgonPhase m b = (m : ℂ) / (z - 1) := by
    unfold mgonPhase
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℂ) * mgonRoot m ^ k) m]
    exact sum_nat_mul_mgonRoot_pow hm
  have hS_lin_star : ∑ c : Fin m, (c.1 : ℂ) * star (mgonPhase m c) = (m : ℂ) / (star z - 1) := by
    have h1 := congrArg star hS_lin
    simp only [star_sum, star_mul', star_div₀, star_sub, star_one, Complex.star_def, map_natCast] at h1
    simpa only [mul_comm, Complex.star_def] using h1
  have hS_rev : ∑ b : Fin m, ((m - 1 - b.1 : ℕ) : ℂ) * mgonPhase m b = -(m : ℂ) / (z - 1) := by
    have hsub : ∀ b : Fin m, ((m - 1 - b.1 : ℕ) : ℂ) = ((m - 1 : ℕ) : ℂ) - (b.1 : ℂ) := fun b => by
      have hle : b.1 ≤ m - 1 := by omega
      rw [Nat.cast_sub hle]
    simp_rw [hsub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mgonPhase_eq_zero hm,
      mul_zero, zero_sub, hS_lin]
    ring
  have h12_sum : (m : ℂ) / (star z - 1) + z * (-(m : ℂ) / (z - 1)) =
      (2 * (m : ℂ)) / (star z - 1) := by
    have hmul : z * star z = 1 := by rw [mul_comm]; exact hzz
    have hstep : z * (-(m : ℂ) / (z - 1)) = (m : ℂ) / (star z - 1) := by
      rw [mul_div_assoc', div_eq_div_iff hz1 hsz1]
      calc z * -(m : ℂ) * (star z - 1)
          = (m : ℂ) * z - (m : ℂ) * (z * star z) := by ring
        _ = (m : ℂ) * z - (m : ℂ) * 1 := by rw [hmul]
        _ = (m : ℂ) * (z - 1) := by ring
    rw [hstep]; ring
  have hre_inv : ((1 : ℂ) / (star z - 1)).re = -(1 / 2 : ℝ) := by
    have h1 : (1 : ℂ) / (star z - 1) = (z - 1) / ((4 * Real.sin (Real.pi / (m : ℝ)) ^ 2 : ℝ) : ℂ) := by
      rw [← hdenom]; field_simp [hsz1, hz1]
    rw [h1, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, hz_re]
    field_simp [hsin_ne]; ring
  have hre_12 : ((2 * (m : ℂ)) / (star z - 1)).re = -(m : ℝ) := by
    have h1 : (2 * (m : ℂ)) / (star z - 1) = ((2 * (m : ℝ) : ℝ) : ℂ) * ((1 : ℂ) / (star z - 1)) := by
      push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_inv]
    ring
  have hre_pair2 : (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      mgonPhase m p.1 * star (mgonPhase m p.2)).re = -(m : ℝ) / 2 := by
    rw [Complex.re_sum]
    have heq : ∀ p : Fin m × Fin m,
        (mgonPhase m p.1 * star (mgonPhase m p.2)).re =
          (star (mgonPhase m p.1) * mgonPhase m p.2).re := fun p => by
      have hc : mgonPhase m p.1 * star (mgonPhase m p.2) =
          star (star (mgonPhase m p.1) * mgonPhase m p.2) := by simp [mul_comm]
      rw [hc, Complex.star_def, Complex.conj_re]
    simp_rw [heq]
    exact sum_pair_re_mgon hm
  have hchoose2 : ((Nat.choose m 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
    have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) / 2 := by
      exact_mod_cast Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0)
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  -- Finish the real-part calculation!
  have htotal : (∑ q ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
      (star (mgonPhase m q.1) * mgonPhase m q.2.1 *
        star (mgonPhase m q.2.2.1) * mgonPhase m q.2.2.2).re) =
      ((∑ q ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
        (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
        (star (mgonPhase m q.1) * mgonPhase m q.2.1 *
          star (mgonPhase m q.2.2.1) * mgonPhase m q.2.2.2)).re) := by
    rw [Complex.re_sum]
  rw [htotal, hfactor]
  have hrew_sum :
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ((∑ a ∈ Finset.univ.filter (fun a : Fin m => a < p.1), star (mgonPhase m a)) *
          mgonPhase m p.1) *
        (star (mgonPhase m p.2) *
          (∑ d ∈ Finset.univ.filter (fun d : Fin m => p.2 < d), mgonPhase m d)) =
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        (1 - mgonPhase m p.1) * (star (mgonPhase m p.2) - z)) /
        ((4 * Real.sin (Real.pi / (m : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hpref p.1, hsuff p.2, div_mul_div_comm, hdenom]
  rw [hrew_sum, Complex.div_ofReal_re, hpair_sum, hS_lin_star, hS_rev, h12_sum]
  simp only [Complex.sub_re, hre_12, hre_pair2, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, hz_re, hchoose2]
  field_simp [hsin_ne]
  ring


end PlanarMgonPOVM

/-! ## Concrete Non-Vacuity Witness -/

example : (∑ r : Fin 3, mgonMatrix 3 r) = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  sum_mgonMatrix_eq_one (by norm_num)

end MatrixInequalities
