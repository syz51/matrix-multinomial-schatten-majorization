import MatrixInequalities.PlanarMgonTrig

/-!
# All-`m` Planar `m`-gon Multinomial Matrix Law 

Proves the exact all-`m` (`m ≥ 3`) planar `m`-gon ordered quartic multinomial law directly on
genuine `2 × 2` complex PSD matrices `A_r = mgonMatrix m r` (`∑_{r=0}^{m-1} A_r = I`):
`M_m^{ord}(A) = 2 - (6 / m²) cot²(π / m)` (relative deficit `(3 / m²) cot²(π / m)`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities

section OrderedQuarticMultinomial

variable {n : Type*} [Fintype n]

/-- At `m = 3`, `orderedQuarticMultinomialSum` equals `trinomialQuarticSum`. -/
theorem orderedQuarticMultinomialSum_three {n : Type u} [Fintype n] (A : Fin 3 → Matrix n n ℂ) :
    orderedQuarticMultinomialSum A = trinomialQuarticSum (A 0) (A 1) (A 2) := by
  unfold orderedQuarticMultinomialSum trinomialQuarticSum
  have hp2 : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  have hp3 : (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2) = {(0, 1, 2)} := by decide
  have hp4 : (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) = ∅ := by decide
  rw [hp2, hp3, hp4, Fin.sum_univ_three]
  simp
  ring

/-- At `m = 4`, `orderedQuarticMultinomialSum` equals `multinomial4QuarticSum`. -/
theorem orderedQuarticMultinomialSum_four {n : Type u} [Fintype n] (A : Fin 4 → Matrix n n ℂ) :
    orderedQuarticMultinomialSum A = multinomial4QuarticSum (A 0) (A 1) (A 2) (A 3) := by
  unfold orderedQuarticMultinomialSum multinomial4QuarticSum
  have hp2 : (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hp3 : (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2) =
      {(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)} := by decide
  have hp4 : (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) =
      {(0, 1, 2, 3)} := by decide
  rw [hp2, hp3, hp4, Fin.sum_univ_four]
  simp
  ring

end OrderedQuarticMultinomial

section PlanarMgonPOVM

lemma card_lt3 (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card = Nat.choose m 3 := by
  have hbij : ((Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card =
      (Finset.powersetCard 3 (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin m)))
      (fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem, Finset.card_pair ht.2.ne]
        simp [ht.1.ne, (lt_trans ht.1 ht.2).ne])
      (fun t1 ht1 t2 ht2 h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
        have hm1 : t1.1 ∈ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin m)) := h ▸ by simp
        have hm2 : t1.2.1 ∈ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin m)) := h ▸ by simp
        have hm3 : t1.2.2 ∈ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin m)) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;> rcases hm3 with h3 | h3 | h3
        all_goals first | (exact Prod.ext h1 (Prod.ext h2 h3)) | omega)
      (fun s hs => by
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
        have sort3 : ∃ x y z : Fin m, x < y ∧ y < z ∧
            ({x, y, z} : Finset (Fin m)) = {a, b, c} := by
          rcases lt_or_gt_of_ne hab with h1 | h1 <;>
          rcases lt_or_gt_of_ne hac with h2 | h2 <;>
          rcases lt_or_gt_of_ne hbc with h3 | h3
          · exact ⟨a, b, c, h1, h3, rfl⟩
          · exact ⟨a, c, b, h2, h3, by ext u; simp; tauto⟩
          · omega
          · exact ⟨c, a, b, h2, h1, by ext u; simp; tauto⟩
          · exact ⟨b, a, c, h1, h2, by ext u; simp; tauto⟩
          · omega
          · exact ⟨b, c, a, h3, h2, by ext u; simp; tauto⟩
          · exact ⟨c, b, a, h3, h1, by ext u; simp; tauto⟩
        obtain ⟨x, y, z, hxy, hyz, heq⟩ := sort3
        exact ⟨(x, y, z), by simp [hxy, hyz], heq⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_lt4 (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)).card = Nat.choose m 4 := by
  have hbij : ((Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)).card =
      (Finset.powersetCard 4 (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun q _ => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)))
      (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hq.2.2.ne]
        · simp [hq.2.1.ne, (lt_trans hq.2.1 hq.2.2).ne]
        · simp [hq.1.ne, (lt_trans hq.1 hq.2.1).ne, (lt_trans hq.1 (lt_trans hq.2.1 hq.2.2)).ne])
      (fun q1 hq1 q2 hq2 h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        have h1 : q1.1 ∈ ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := h ▸ by simp
        have h2 : q1.2.1 ∈ ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := h ▸ by simp
        have h3 : q1.2.2.1 ∈ ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := h ▸ by simp
        have h4 : q1.2.2.2 ∈ ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := h ▸ by simp
        have hmin1 : q1.1 ≤ q2.1 := by
          have : q2.1 ∈ ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset (Fin m)) := h.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with e | e | e | e <;> omega
        have hmin2 : q2.1 ≤ q1.1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with e | e | e | e <;> omega
        have eq1 : q1.1 = q2.1 := le_antisymm hmin1 hmin2
        have hsub : ({q1.2.1, q1.2.2.1, q1.2.2.2} : Finset (Fin m)) = {q2.2.1, q2.2.2.1, q2.2.2.2} := by
          have := congrArg (fun s => s.erase q1.1) h
          rw [Finset.erase_insert (by simp [hq1.1.ne, (lt_trans hq1.1 hq1.2.1).ne,
                (lt_trans hq1.1 (lt_trans hq1.2.1 hq1.2.2)).ne]),
              eq1, Finset.erase_insert (by simp [hq2.1.ne, (lt_trans hq2.1 hq2.2.1).ne,
                (lt_trans hq2.1 (lt_trans hq2.2.1 hq2.2.2)).ne])] at this
          exact this
        have h2' : q1.2.1 ∈ ({q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := hsub ▸ by simp
        have h3' : q1.2.2.1 ∈ ({q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := hsub ▸ by simp
        have h4' : q1.2.2.2 ∈ ({q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := hsub ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2' h3' h4'
        rcases h2' with e2 | e2 | e2 <;> rcases h3' with e3 | e3 | e3 <;> rcases h4' with e4 | e4 | e4
        all_goals first | (exact Prod.ext eq1 (Prod.ext e2 (Prod.ext e3 e4))) | omega)
      (fun s hs => by
        rw [Finset.mem_powersetCard] at hs
        let e : Fin 4 ↪o Fin m := s.orderEmbOfFin hs.2
        refine ⟨(e 0, e 1, e 2, e 3), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩
        · ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s hs.2 _
          · intro hx
            have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨i, rfl⟩ := hmem
            fin_cases i <;> simp)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]



/-- Helper: in any strictly ordered triple `a < b < c` of `Fin m`, each ordered pair `r < s`
appears `m - 2` times across the 3 pairs `(a,b), (a,c), (b,c)`. -/
private lemma sum_triple_pair_re_mgon {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m × Fin m → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
      (f (t.1, t.2.1) + f (t.1, t.2.2) + f (t.2.1, t.2.2)) =
    ((m - 2 : ℕ) : ℝ) *
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), f p := by
  have h1 : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      ((m - 2 : ℕ) : ℝ) * f p =
        (∑ c ∈ Finset.univ.filter (fun c : Fin m => p.2 < c), f p) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin m => p.1 < b ∧ b < p.2), f p) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin m => a < p.1), f p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← add_mul, ← add_mul]
    congr 1
    have hdisj1 : Disjoint (Finset.univ.filter (fun c : Fin m => p.2 < c))
        (Finset.univ.filter (fun b : Fin m => p.1 < b ∧ b < p.2)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hdisj2 : Disjoint ((Finset.univ.filter (fun c : Fin m => p.2 < c)) ∪
        (Finset.univ.filter (fun b : Fin m => p.1 < b ∧ b < p.2)))
        (Finset.univ.filter (fun a : Fin m => a < p.1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h | h <;> omega
    have hunion : (Finset.univ.filter (fun c : Fin m => p.2 < c)) ∪
        (Finset.univ.filter (fun b : Fin m => p.1 < b ∧ b < p.2)) ∪
        (Finset.univ.filter (fun a : Fin m => a < p.1)) =
        (Finset.univ : Finset (Fin m)) \ {p.1, p.2} := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((h | h) | h) <;> (push Not; constructor <;> omega)
      · intro h; push Not at h
        rcases lt_or_gt_of_ne h.1 with h1 | h1
        · exact Or.inr h1
        · rcases lt_or_gt_of_ne h.2 with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inl (Or.inl h2)
    have hcard : (Finset.univ.filter (fun c : Fin m => p.2 < c)).card +
        (Finset.univ.filter (fun b : Fin m => p.1 < b ∧ b < p.2)).card +
        (Finset.univ.filter (fun a : Fin m => a < p.1)).card = m - 2 := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
        hunion, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hp.ne]
    exact_mod_cast hcard.symm
  rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ t ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2), f (t.1, t.2.1) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ∑ _c ∈ Finset.univ.filter (fun c : Fin m => p.2 < c), f p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun t _ => ⟨(t.1, t.2.1), t.2.2⟩)
      (fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [ht.1, ht.2])
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun s hs => by
        rcases s with ⟨⟨a, b⟩, c⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨(a, b, c), by simp [hs.1, hs.2], rfl⟩)
      (fun _ _ => rfl)
  have hB : ∑ t ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2), f (t.1, t.2.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ∑ _b ∈ Finset.univ.filter (fun b : Fin m => p.1 < b ∧ b < p.2), f p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun t _ => ⟨(t.1, t.2.2), t.2.1⟩)
      (fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [lt_trans ht.1 ht.2, ht.1, ht.2])
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun s hs => by
        rcases s with ⟨⟨a, c⟩, b⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨(a, b, c), by simp [hs.2.1, hs.2.2], rfl⟩)
      (fun _ _ => rfl)
  have hC : ∑ t ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2), f (t.2.1, t.2.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ∑ _a ∈ Finset.univ.filter (fun a : Fin m => a < p.1), f p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun t _ => ⟨(t.2.1, t.2.2), t.1⟩)
      (fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; simp [ht.1, ht.2])
      (fun t1 _ t2 _ h => by rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩; simp_all)
      (fun s hs => by
        rcases s with ⟨⟨b, c⟩, a⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨(a, b, c), by simp [hs.1, hs.2], rfl⟩)
      (fun _ _ => rfl)
  have _ := hm
  rw [hA, hB, hC]

/-- Helper: in any strictly ordered quadruple `a < b < c < d` of `Fin m`, each ordered pair
`r < s` appears `C(m - 2, 2)` times across the 6 pairs of `{a, b, c, d}`. -/
private lemma sum_quad_pair_re_mgon {m : ℕ} (f : Fin m × Fin m → ℝ) :
    ∑ q ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
      (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
      (f (q.1, q.2.1) + f (q.1, q.2.2.1) + f (q.1, q.2.2.2) +
        f (q.2.1, q.2.2.1) + f (q.2.1, q.2.2.2) + f (q.2.2.1, q.2.2.2)) =
    ((Nat.choose (m - 2) 2 : ℕ) : ℝ) *
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), f p := by
  let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  let quads := (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
    (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)
  have hq_eq : ∀ q ∈ quads,
      f (q.1, q.2.1) + f (q.1, q.2.2.1) + f (q.1, q.2.2.2) +
        f (q.2.1, q.2.2.1) + f (q.2.1, q.2.2.2) + f (q.2.2.1, q.2.2.2) =
      ∑ p ∈ pairs,
        if p.1 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)) ∧
           p.2 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)) then f p else 0 := by
    intro q hq
    simp only [quads, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [← Finset.sum_filter]
    have hfilt : pairs.filter (fun p =>
        p.1 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)) ∧
        p.2 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m))) =
        {(q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2),
         (q.2.1, q.2.2.1), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)} := by
      ext ⟨x, y⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, (rfl | rfl | rfl | rfl), (rfl | rfl | rfl | rfl)⟩ <;>
          first | (left; exact ⟨rfl, rfl⟩) | (right; left; exact ⟨rfl, rfl⟩) |
                  (right; right; left; exact ⟨rfl, rfl⟩) | (right; right; right; left; exact ⟨rfl, rfl⟩) |
                  (right; right; right; right; left; exact ⟨rfl, rfl⟩) |
                  (right; right; right; right; right; exact ⟨rfl, rfl⟩) | omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          refine ⟨by omega, by simp, by simp⟩
    rw [hfilt]
    rcases q with ⟨a, b, c, d⟩
    dsimp only at hq ⊢
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  rw [Finset.sum_congr rfl hq_eq, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  -- Count quadruples `q ∈ quads` containing both `p.1` and `p.2`: bijection with 2-subsets of `univ \ {p.1, p.2}`!
  have hcard : (quads.filter (fun q =>
      p.1 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)) ∧
      p.2 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)))).card =
      (Finset.powersetCard 2 ((Finset.univ : Finset (Fin m)) \ {p.1, p.2})).card := by
    refine Finset.card_bij
      (fun q _ => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)) \ {p.1, p.2})
      (fun q hq => by
        simp only [quads, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [Finset.mem_powersetCard]
        have hsub : ({p.1, p.2} : Finset (Fin m)) ⊆ {q.1, q.2.1, q.2.2.1, q.2.2.2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hq.2.1; exact hq.2.2]
        have hq4 : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hq.1.2.2.ne]
          · simp [hq.1.2.1.ne, (lt_trans hq.1.2.1 hq.1.2.2).ne]
          · simp [hq.1.1.ne, (lt_trans hq.1.1 hq.1.2.1).ne, (lt_trans hq.1.1 (lt_trans hq.1.2.1 hq.1.2.2)).ne]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hsub, hq4, Finset.card_pair hp.ne])
      (fun q1 hq1 q2 hq2 h => by
        simp only [quads, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        have hsub1 : ({p.1, p.2} : Finset (Fin m)) ⊆ {q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hq1.2.1; exact hq1.2.2]
        have hsub2 : ({p.1, p.2} : Finset (Fin m)) ⊆ {q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hq2.2.1; exact hq2.2.2]
        have hset : ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset (Fin m)) =
            {q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} := by
          rw [← Finset.sdiff_union_of_subset hsub1, ← Finset.sdiff_union_of_subset hsub2, h]
        have hmin1 : q1.1 ≤ q2.1 := by
          have : q2.1 ∈ ({q1.1, q1.2.1, q1.2.2.1, q1.2.2.2} : Finset (Fin m)) := hset.symm ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with e | e | e | e <;> omega
        have hmin2 : q2.1 ≤ q1.1 := by
          have : q1.1 ∈ ({q2.1, q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := hset ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with e | e | e | e <;> omega
        have eq1 : q1.1 = q2.1 := le_antisymm hmin1 hmin2
        have hsub3 : ({q1.2.1, q1.2.2.1, q1.2.2.2} : Finset (Fin m)) = {q2.2.1, q2.2.2.1, q2.2.2.2} := by
          have := congrArg (fun s => s.erase q1.1) hset
          rw [Finset.erase_insert (by simp [hq1.1.1.ne, (lt_trans hq1.1.1 hq1.1.2.1).ne,
                (lt_trans hq1.1.1 (lt_trans hq1.1.2.1 hq1.1.2.2)).ne]),
              eq1, Finset.erase_insert (by simp [hq2.1.1.ne, (lt_trans hq2.1.1 hq2.1.2.1).ne,
                (lt_trans hq2.1.1 (lt_trans hq2.1.2.1 hq2.1.2.2)).ne])] at this
          exact this
        have h2' : q1.2.1 ∈ ({q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := hsub3 ▸ by simp
        have h3' : q1.2.2.1 ∈ ({q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := hsub3 ▸ by simp
        have h4' : q1.2.2.2 ∈ ({q2.2.1, q2.2.2.1, q2.2.2.2} : Finset (Fin m)) := hsub3 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2' h3' h4'
        rcases h2' with e2 | e2 | e2 <;> rcases h3' with e3 | e3 | e3 <;> rcases h4' with e4 | e4 | e4
        all_goals first | (exact Prod.ext eq1 (Prod.ext e2 (Prod.ext e3 e4))) | omega)
      (fun s hs => by
        rw [Finset.mem_powersetCard] at hs
        have hdisj : Disjoint s ({p.1, p.2} : Finset (Fin m)) := by
          rw [Finset.disjoint_left]; intro x hx
          exact (Finset.mem_sdiff.mp (hs.1 hx)).2
        have hcard4 : (s ∪ {p.1, p.2}).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, hs.2, Finset.card_pair hp.ne]
        let e : Fin 4 ↪o Fin m := (s ∪ {p.1, p.2}).orderEmbOfFin hcard4
        have hset4 : ({e 0, e 1, e 2, e 3} : Finset (Fin m)) = s ∪ {p.1, p.2} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem _ hcard4 _
          · intro hx
            have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨i, rfl⟩ := hmem
            fin_cases i <;> simp
        refine ⟨(e 0, e 1, e 2, e 3), ?_, ?_⟩
        · simp only [quads, Finset.mem_filter, Finset.mem_univ, true_and, hset4]
          exact ⟨⟨e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩,
            Finset.mem_union_right _ (by simp), Finset.mem_union_right _ (by simp)⟩
        · rw [hset4, Finset.union_sdiff_cancel_right hdisj])
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_pair hp.ne]

/-- **All-`m` Planar `m`-gon POVM Exact Ordered Quartic Multinomial Law (`m ≥ 3`):**
For every `m ≥ 3`, the regular `2 × 2` planar `m`-gon POVM `A_r = mgonMatrix m r` satisfies:
`Re tr((∑ r, A_r)⁴) = 2` and
`orderedQuarticMultinomialSum (mgonMatrix m) = 2 - (6 / m²) * (cos (π / m) / sin (π / m))²`
(equivalently relative deficit `(3 / m²) cot²(π / m)`). -/
theorem planar_mgon_ordered_multinomial_exact {m : ℕ} (hm : 3 ≤ m) :
    let S := ∑ r : Fin m, mgonMatrix m r
    (∀ r : Fin m, (mgonMatrix m r).PosSemidef) ∧
      S = 1 ∧
      ((S * S * S * S).trace).re = 2 ∧
      orderedQuarticMultinomialSum (mgonMatrix m) =
        2 - (6 / (m : ℝ) ^ 2) * (Real.cos (Real.pi / (m : ℝ)) / Real.sin (Real.pi / (m : ℝ))) ^ 2 ∧
      ((S * S * S * S).trace).re - orderedQuarticMultinomialSum (mgonMatrix m) =
        (3 / (m : ℝ) ^ 2) * (Real.cos (Real.pi / (m : ℝ)) / Real.sin (Real.pi / (m : ℝ))) ^ 2 *
          ((S * S * S * S).trace).re := by
  intro S
  have hS1 : S = 1 := sum_mgonMatrix_eq_one hm
  have htrS4 : ((S * S * S * S).trace).re = 2 := by
    rw [hS1]; simp [Matrix.trace, Matrix.diag]
  set C : Fin m × Fin m → ℝ := fun p => (star (mgonPhase m p.1) * mgonPhase m p.2).re
  have hC_diag : ∀ a : Fin m, C (a, a) = 1 := fun a => by
    dsimp only [C]; rw [mgonPhase_mul_star]; simp
  have hC_symm : ∀ a b : Fin m, C (b, a) = C (a, b) := fun a b => by
    dsimp only [C]
    have hc : star (mgonPhase m b) * mgonPhase m a = star (star (mgonPhase m a) * mgonPhase m b) := by
      simp [mul_comm]
    rw [hc, Complex.star_def, Complex.conj_re]
  have hC_sum : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), C p =
      -(m : ℝ) / 2 := sum_pair_re_mgon hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_ne : Real.sin (Real.pi / (m : ℝ)) ≠ 0 := by
    have h1 : 0 < Real.pi / (m : ℝ) := by positivity
    have h2 : Real.pi / (m : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m)]
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
  -- Evaluate each of the 5 sums in `orderedQuarticMultinomialSum (mgonMatrix m)`:
  have hS1_sum : ∑ a : Fin m, ((mgonMatrix m a * mgonMatrix m a * mgonMatrix m a * mgonMatrix m a).trace).re =
      (1 / (m : ℝ) ^ 4) * (16 * (m : ℝ)) := by
    have hpt : ∀ a : Fin m,
        ((mgonMatrix m a * mgonMatrix m a * mgonMatrix m a * mgonMatrix m a).trace).re =
          (1 / (m : ℝ) ^ 4) * 16 := fun a => by
      rw [re_trace_mgonMatrix_quad hm a a a a]
      have h1 : (star (mgonPhase m a) * mgonPhase m a).re = 1 := hC_diag a
      have h2 : (star (mgonPhase m a) * mgonPhase m a *
          star (mgonPhase m a) * mgonPhase m a).re = 1 := by
        rw [mgonPhase_mul_star, one_mul, mgonPhase_mul_star]; simp
      rw [h1, h2]; ring
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hS2_sum :
      4 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        (((mgonMatrix m p.1 * mgonMatrix m p.1 * mgonMatrix m p.1 * mgonMatrix m p.2).trace).re +
         ((mgonMatrix m p.1 * mgonMatrix m p.2 * mgonMatrix m p.2 * mgonMatrix m p.2).trace).re) =
      (1 / (m : ℝ) ^ 4) * (64 * ((Nat.choose m 2 : ℕ) : ℝ) - 32 * (m : ℝ)) := by
    have hpt : ∀ p : Fin m × Fin m,
        (((mgonMatrix m p.1 * mgonMatrix m p.1 * mgonMatrix m p.1 * mgonMatrix m p.2).trace).re +
         ((mgonMatrix m p.1 * mgonMatrix m p.2 * mgonMatrix m p.2 * mgonMatrix m p.2).trace).re) =
          (1 / (m : ℝ) ^ 4) * (16 + 16 * C p) := fun p => by
      rw [re_trace_mgonMatrix_quad hm p.1 p.1 p.1 p.2, re_trace_mgonMatrix_quad hm p.1 p.2 p.2 p.2]
      have haa : (star (mgonPhase m p.1) * mgonPhase m p.1).re = 1 := hC_diag p.1
      have hbb : (star (mgonPhase m p.2) * mgonPhase m p.2).re = 1 := hC_diag p.2
      have hba : (star (mgonPhase m p.2) * mgonPhase m p.1).re = C p := hC_symm p.1 p.2
      have hq1 : (star (mgonPhase m p.1) * mgonPhase m p.1 *
          star (mgonPhase m p.1) * mgonPhase m p.2).re = C p := by
        rw [mgonPhase_mul_star, one_mul]
      have hq2 : (star (mgonPhase m p.1) * mgonPhase m p.2 *
          star (mgonPhase m p.2) * mgonPhase m p.2).re = C p := by
        have : star (mgonPhase m p.1) * mgonPhase m p.2 *
            star (mgonPhase m p.2) * mgonPhase m p.2 =
            star (mgonPhase m p.1) * (mgonPhase m p.2 * star (mgonPhase m p.2)) * mgonPhase m p.2 := by ring
        rw [this, mgonPhase_star_mul, mul_one]
      rw [haa, hbb, hba, hq1, hq2]; change _ = (1 / (m : ℝ) ^ 4) * (16 + 16 * C p); ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_lt2,
      nsmul_eq_mul, ← Finset.mul_sum, hC_sum]
    ring
  have hS3_sum :
      6 * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ((mgonMatrix m p.1 * mgonMatrix m p.1 * mgonMatrix m p.2 * mgonMatrix m p.2).trace).re =
      (1 / (m : ℝ) ^ 4) * (48 * ((Nat.choose m 2 : ℕ) : ℝ) - 24 * (m : ℝ)) := by
    have hpt : ∀ p : Fin m × Fin m,
        ((mgonMatrix m p.1 * mgonMatrix m p.1 * mgonMatrix m p.2 * mgonMatrix m p.2).trace).re =
          (1 / (m : ℝ) ^ 4) * (8 + 8 * C p) := fun p => by
      rw [re_trace_mgonMatrix_quad hm p.1 p.1 p.2 p.2]
      have haa : (star (mgonPhase m p.1) * mgonPhase m p.1).re = 1 := hC_diag p.1
      have hbb : (star (mgonPhase m p.2) * mgonPhase m p.2).re = 1 := hC_diag p.2
      have hba : (star (mgonPhase m p.2) * mgonPhase m p.1).re = C p := hC_symm p.1 p.2
      have hq : (star (mgonPhase m p.1) * mgonPhase m p.1 *
          star (mgonPhase m p.2) * mgonPhase m p.2).re = 1 := by
        rw [mgonPhase_mul_star, one_mul, mgonPhase_mul_star]; simp
      rw [haa, hbb, hba, hq]; change _ = (1 / (m : ℝ) ^ 4) * (8 + 8 * C p); ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_lt2,
      nsmul_eq_mul, ← Finset.mul_sum, hC_sum]
    ring
  have hS4_sum :
      12 * ∑ t ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)).filter
        (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
        (((mgonMatrix m t.1 * mgonMatrix m t.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.2).trace).re
          + ((mgonMatrix m t.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.2).trace).re
          + ((mgonMatrix m t.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.2 * mgonMatrix m t.2.2).trace).re) =
      (1 / (m : ℝ) ^ 4) * (144 * ((Nat.choose m 3 : ℕ) : ℝ) - 72 * ((m - 2 : ℕ) : ℝ) * (m : ℝ)) := by
    have hpt : ∀ t : Fin m × Fin m × Fin m,
        (((mgonMatrix m t.1 * mgonMatrix m t.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.2).trace).re
          + ((mgonMatrix m t.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.2).trace).re
          + ((mgonMatrix m t.1 * mgonMatrix m t.2.1 * mgonMatrix m t.2.2 * mgonMatrix m t.2.2).trace).re) =
        (1 / (m : ℝ) ^ 4) * (12 + 12 * (C (t.1, t.2.1) + C (t.1, t.2.2) + C (t.2.1, t.2.2))) := by
      intro t
      rw [re_trace_mgonMatrix_quad hm t.1 t.1 t.2.1 t.2.2,
          re_trace_mgonMatrix_quad hm t.1 t.2.1 t.2.1 t.2.2,
          re_trace_mgonMatrix_quad hm t.1 t.2.1 t.2.2 t.2.2]
      have h11 : (star (mgonPhase m t.1) * mgonPhase m t.1).re = 1 := hC_diag t.1
      have h22 : (star (mgonPhase m t.2.1) * mgonPhase m t.2.1).re = 1 := hC_diag t.2.1
      have h33 : (star (mgonPhase m t.2.2) * mgonPhase m t.2.2).re = 1 := hC_diag t.2.2
      have h31 : (star (mgonPhase m t.2.2) * mgonPhase m t.1).re = C (t.1, t.2.2) := hC_symm t.1 t.2.2
      have hq1 : (star (mgonPhase m t.1) * mgonPhase m t.1 *
          star (mgonPhase m t.2.1) * mgonPhase m t.2.2).re = C (t.2.1, t.2.2) := by
        rw [mgonPhase_mul_star, one_mul]
      have hq2 : (star (mgonPhase m t.1) * mgonPhase m t.2.1 *
          star (mgonPhase m t.2.1) * mgonPhase m t.2.2).re = C (t.1, t.2.2) := by
        have : star (mgonPhase m t.1) * mgonPhase m t.2.1 *
            star (mgonPhase m t.2.1) * mgonPhase m t.2.2 =
            star (mgonPhase m t.1) * (mgonPhase m t.2.1 * star (mgonPhase m t.2.1)) * mgonPhase m t.2.2 := by ring
        rw [this, mgonPhase_star_mul, mul_one]
      have hq3 : (star (mgonPhase m t.1) * mgonPhase m t.2.1 *
          star (mgonPhase m t.2.2) * mgonPhase m t.2.2).re = C (t.1, t.2.1) := by
        have : star (mgonPhase m t.1) * mgonPhase m t.2.1 *
            star (mgonPhase m t.2.2) * mgonPhase m t.2.2 =
            (star (mgonPhase m t.1) * mgonPhase m t.2.1) * (star (mgonPhase m t.2.2) * mgonPhase m t.2.2) := by ring
        rw [this, mgonPhase_mul_star, mul_one]
      rw [h11, h22, h33, h31, hq1, hq2, hq3]
      change _ = (1 / (m : ℝ) ^ 4) * (12 + 12 * (C (t.1, t.2.1) + C (t.1, t.2.2) + C (t.2.1, t.2.2)))
      ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_lt3,
      nsmul_eq_mul, ← Finset.mul_sum, sum_triple_pair_re_mgon hm C, hC_sum]
    ring
  have hS5_sum :
      24 * ∑ q ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
        (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2),
        ((mgonMatrix m q.1 * mgonMatrix m q.2.1 * mgonMatrix m q.2.2.1 * mgonMatrix m q.2.2.2).trace).re =
      (1 / (m : ℝ) ^ 4) *
        (48 * ((Nat.choose m 4 : ℕ) : ℝ) - 24 * ((Nat.choose (m - 2) 2 : ℕ) : ℝ) * (m : ℝ) +
          12 * (m : ℝ) * ((m : ℝ) - 1) - 6 * (m : ℝ) ^ 2 / Real.sin (Real.pi / (m : ℝ)) ^ 2) := by
    have hpt : ∀ q : Fin m × Fin m × Fin m × Fin m,
        ((mgonMatrix m q.1 * mgonMatrix m q.2.1 * mgonMatrix m q.2.2.1 * mgonMatrix m q.2.2.2).trace).re =
        (1 / (m : ℝ) ^ 4) *
          (2
            + 2 * (C (q.1, q.2.1) + C (q.1, q.2.2.1) + C (q.1, q.2.2.2) +
                C (q.2.1, q.2.2.1) + C (q.2.1, q.2.2.2) + C (q.2.2.1, q.2.2.2))
            + 2 * (star (mgonPhase m q.1) * mgonPhase m q.2.1 *
                star (mgonPhase m q.2.2.1) * mgonPhase m q.2.2.2).re) := fun q => by
      rw [re_trace_mgonMatrix_quad hm q.1 q.2.1 q.2.2.1 q.2.2.2]
      have h41 : (star (mgonPhase m q.2.2.2) * mgonPhase m q.1).re = C (q.1, q.2.2.2) := hC_symm q.1 q.2.2.2
      rw [h41]; change _ = (1 / (m : ℝ) ^ 4) * _; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_lt4,
      nsmul_eq_mul, ← Finset.mul_sum, sum_quad_pair_re_mgon C, hC_sum]
    have hqalt := sum_quad_alt_phase_mgon hm
    linear_combination (2 / (m : ℝ) ^ 4) * hqalt
  -- Cast binomial coefficients as polynomials in `(m : ℝ)`
  have hc2 : ((Nat.choose m 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) / 2 := by
      exact_mod_cast Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0)
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hc2m2 : ((Nat.choose (m - 2) 2 : ℕ) : ℝ) = ((m : ℝ) - 2) * ((m : ℝ) - 3) / 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (m - 2) * (m - 2 - 1) := (Nat.even_mul_pred_self (m - 2)).two_dvd
    have hcast : (((m - 2) * (m - 2 - 1) / 2 : ℕ) : ℝ) = (((m - 2) * (m - 2 - 1) : ℕ) : ℝ) / 2 := by
      exact_mod_cast Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0)
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m - 2),
      Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast; ring
  have hc3 : ((Nat.choose m 3 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose m 3
    have h3 : Nat.factorial 3 = 6 := by decide
    have hdesc : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [h3, hdesc] at h
    have hR : ((m * (m - 1) * (m - 2) : ℕ) : ℝ) = 6 * ((Nat.choose m 3 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_sub (by omega : 2 ≤ m)] at hR
    push_cast at hR; linarith
  have hc4 : ((Nat.choose m 4 : ℕ) : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) / 24 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose m 4
    have h4 : Nat.factorial 4 = 24 := by decide
    have hdesc : m.descFactorial 4 = m * (m - 1) * (m - 2) * (m - 3) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [h4, hdesc] at h
    have hR : ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) = 24 * ((Nat.choose m 4 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 3 ≤ m)] at hR
    push_cast at hR; linarith
  have hcast_m2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; rfl
  have hM4 : orderedQuarticMultinomialSum (mgonMatrix m) =
      2 - (6 / (m : ℝ) ^ 2) * (Real.cos (Real.pi / (m : ℝ)) / Real.sin (Real.pi / (m : ℝ))) ^ 2 := by
    unfold orderedQuarticMultinomialSum
    rw [hS1_sum, hS2_sum, hS3_sum, hS4_sum, hS5_sum, hc2, hc2m2, hc3, hc4, hcast_m2]
    have hcos : Real.cos (Real.pi / (m : ℝ)) ^ 2 = 1 - Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (Real.pi / (m : ℝ))]
    field_simp [hm0, hsin_ne]
    rw [hcos]
    ring
  refine ⟨fun r => mgonMatrix_posSemidef r, hS1, htrS4, hM4, ?_⟩
  rw [htrS4, hM4]; ring

end PlanarMgonPOVM

/-! ## Concrete Non-Vacuity Witness (`m = 5` Regular Pentagon) -/

example :
    let S := ∑ r : Fin 5, mgonMatrix 5 r
    (∀ r : Fin 5, (mgonMatrix 5 r).PosSemidef) ∧
      S = 1 ∧
      orderedQuarticMultinomialSum (mgonMatrix 5) =
        2 - (6 / (5 : ℝ) ^ 2) * (Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5)) ^ 2 := by
  have h := planar_mgon_ordered_multinomial_exact (m := 5) (by omega)
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

end MatrixInequalities
