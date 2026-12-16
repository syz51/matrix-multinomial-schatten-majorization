/-
Foundations of `LibF` (`matrix-inequalities`):
All-`d` Universal Ky Fan Weak Majorization for Bounded Hermitian Sandwiches .

Combines `CourantFischerMirror` (`mirror_eigenvalues₀_le`) and `DouglasFactorization`
(`hermitian_sandwich_douglas_factorization`, `block_trace_cancel_step2`) with
`KyFanDominance` (`fan_dominance_schatten_rpow`, `re_trace_proj_mul_le_sum_eigenvalues₀`)
to prove for every `d ≥ 1`, PSD `S`, Hermitian `H` with `S ± H ≥ 0`:
1. `hermitian_sandwich_kyFan_le`: `F_k(S² - 2 H²) ≤ F_k(S²)` for all `k ≤ d`.
2. `hermitian_sandwich_schatten_rpow_le`: `‖S² - 2 H²‖_{S_p}^p ≤ ‖S²‖_{S_p}^p` for all `p ≥ 1`.
-/
import MatrixInequalities.LibF.DouglasFactorization

set_option autoImplicit false

universe u

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section HermitianSandwichHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma conjDiag_isHermitian (U : Matrix n n ℂ) (d : n → ℂ)
    (hd : ∀ i, star (d i) = d i) :
    (U * Matrix.diagonal d * star U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  have hsd : star d = d := funext fun i => by simpa only [Pi.star_apply] using hd i
  rw [hsd, Matrix.mul_assoc]

private lemma conjDiag_mul {U : Matrix n n ℂ} (hU : star U * U = 1) (d₁ d₂ : n → ℂ) :
    (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * star U := by
  calc (U * Matrix.diagonal d₁ * star U) * (U * Matrix.diagonal d₂ * star U)
      = U * (Matrix.diagonal d₁ * (star U * U) * Matrix.diagonal d₂) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * star U := by
        rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma conjDiag_indicator_mul_self {U : Matrix n n ℂ} (hU : star U * U = 1) (I : Finset n) :
    (U * Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0) * star U) *
      (U * Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0) * star U) =
      U * Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0) * star U := by
  rw [conjDiag_mul hU]
  have hd : (fun i : n => (if i ∈ I then (1 : ℂ) else 0) * (if i ∈ I then (1 : ℂ) else 0)) =
      (fun i : n => if i ∈ I then (1 : ℂ) else 0) := funext fun i => by split_ifs <;> simp
  rw [hd]

private lemma re_trace_conjDiag_indicator {U : Matrix n n ℂ} (hU : star U * U = 1) (I : Finset n) :
    ((U * Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0) * star U).trace).re =
      (I.card : ℝ) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  have h1 : ∑ i : n, (if i ∈ I then (1 : ℂ) else 0).re = ∑ i : n, if i ∈ I then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma frobSq_sub_proj_le {S Pp Pm : Matrix n n ℂ}
    (hSh : S.IsHermitian) (hPph : Pp.IsHermitian) (hPmh : Pm.IsHermitian)
    (hPmid : Pm * Pm = Pm) (hPpPm : Pp * Pm = 0) :
    frobSq (Pp * S * (1 - Pp - Pm)) ≤ frobSq (Pp * S * (1 - Pp)) := by
  set Pperp : Matrix n n ℂ := 1 - Pp
  have hPperph : Pperp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPph.eq]
  have hPmPp : Pm * Pp = 0 := by
    have := congrArg Matrix.conjTranspose hPpPm
    rwa [Matrix.conjTranspose_mul, hPph.eq, hPmh.eq, Matrix.conjTranspose_zero] at this
  have hPmPperp : Pm * Pperp = Pm := by
    dsimp only [Pperp]; rw [Matrix.mul_sub, Matrix.mul_one, hPmPp, sub_zero]
  have hQh : (Pperp - Pm).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hPperph.eq, hPmh.eq]
  have hsplit : Pp * S * Pperp = Pp * S * (Pperp - Pm) + Pp * S * Pm := by
    rw [← Matrix.mul_add, sub_add_cancel]
  have hcross : ((Pp * S * (Pperp - Pm))ᴴ * (Pp * S * Pm)).trace = 0 := by
    have h1 : (Pp * S * (Pperp - Pm))ᴴ = (Pperp - Pm) * (S * Pp) := by
      rw [Matrix.conjTranspose_mul (Pp * S) (Pperp - Pm), Matrix.conjTranspose_mul Pp S,
        hQh.eq, hPph.eq, hSh.eq]
    have hPmQ : Pm * (Pperp - Pm) = 0 := by rw [Matrix.mul_sub, hPmPperp, hPmid, sub_self]
    rw [h1]
    calc ((Pperp - Pm) * (S * Pp) * (Pp * S * Pm)).trace
        = ((Pperp - Pm) * ((S * Pp) * (Pp * S * Pm))).trace := by rw [Matrix.mul_assoc]
      _ = ((S * Pp) * (Pp * S * Pm) * (Pperp - Pm)).trace := Matrix.trace_mul_comm _ _
      _ = ((S * Pp) * (Pp * S * (Pm * (Pperp - Pm)))).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPmQ, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
  have hcross' : ((Pp * S * Pm)ᴴ * (Pp * S * (Pperp - Pm))).trace = 0 := by
    have := congrArg star hcross
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at this
    simpa using this
  have hexpF : frobSq (Pp * S * Pperp) = frobSq (Pp * S * (Pperp - Pm)) + frobSq (Pp * S * Pm) := by
    unfold frobSq
    rw [hsplit, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross, hcross',
      add_zero, zero_add, Complex.add_re]
  have hnn : 0 ≤ frobSq (Pp * S * Pm) := frobSq_nonneg (Pp * S * Pm)
  linarith

private lemma compression_trace_dom {S Pp PE : Matrix n n ℂ}
    (hSh : S.IsHermitian) (hPph : Pp.IsHermitian) (hPpid : Pp * Pp = Pp)
    (hPEh : PE.IsHermitian) (hPEid : PE * PE = PE) (hPpPE : Pp * PE = 0) :
    let Pperp := 1 - Pp
    let Ssub := Pperp * S * Pperp
    ((PE * (Ssub * Ssub)).trace).re ≤ ((PE * (S * S)).trace).re := by
  intro Pperp Ssub
  have hPperph : Pperp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPph.eq]
  have hPperpid : Pperp * Pperp = Pperp := by
    dsimp only [Pperp]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPpid]; abel
  have hPEPp : PE * Pp = 0 := by
    have := congrArg Matrix.conjTranspose hPpPE
    rwa [Matrix.conjTranspose_mul, hPph.eq, hPEh.eq, Matrix.conjTranspose_zero] at this
  have hdiff : (Pperp * (S * S) * Pperp - Ssub * Ssub).PosSemidef := by
    have hid : Pperp * (S * S) * Pperp - Ssub * Ssub = (Pp * S * Pperp)ᴴ * (Pp * S * Pperp) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPperph.eq, hPph.eq, hSh.eq]
      have h1 : Pp + Pperp = 1 := by dsimp only [Pperp]; abel
      dsimp only [Ssub]
      calc Pperp * (S * S) * Pperp - Pperp * S * Pperp * (Pperp * S * Pperp)
          = Pperp * S * (Pp + Pperp) * S * Pperp - Pperp * S * (Pperp * Pperp) * S * Pperp := by
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pperp * S * Pp * S * Pperp := by
            rw [hPperpid, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel
        _ = Pperp * S * (Pp * Pp) * S * Pperp := by rw [hPpid]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hid]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hPE_Pperp : Pperp * PE = PE := by
    dsimp only [Pperp]; rw [Matrix.sub_mul, Matrix.one_mul, hPpPE, sub_zero]
  have hPE_Pperp' : PE * Pperp = PE := by
    dsimp only [Pperp]; rw [Matrix.mul_sub, Matrix.mul_one, hPEPp, sub_zero]
  have hq := MatrixInequalities.re_trace_conjTranspose_mul_posSemidef_mul_nonneg hdiff PE
  have hrew : (PEᴴ * (Pperp * (S * S) * Pperp - Ssub * Ssub) * PE).trace =
      (PE * (S * S)).trace - (PE * (Ssub * Ssub)).trace := by
    rw [hPEh.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    have h1 : (PE * (Pperp * (S * S) * Pperp) * PE).trace = (PE * (S * S)).trace := by
      calc (PE * (Pperp * (S * S) * Pperp) * PE).trace
          = ((PE * Pperp) * (S * S) * (Pperp * PE)).trace := by simp only [Matrix.mul_assoc]
        _ = (PE * (S * S) * PE).trace := by rw [hPE_Pperp', hPE_Pperp]
        _ = (PE * (PE * (S * S))).trace := Matrix.trace_mul_comm _ _
        _ = (PE * (S * S)).trace := by rw [← Matrix.mul_assoc, hPEid]
    have h2 : (PE * (Ssub * Ssub) * PE).trace = (PE * (Ssub * Ssub)).trace := by
      calc (PE * (Ssub * Ssub) * PE).trace
          = (PE * (PE * (Ssub * Ssub))).trace := Matrix.trace_mul_comm _ _
        _ = (PE * (Ssub * Ssub)).trace := by rw [← Matrix.mul_assoc, hPEid]
    rw [h1, h2]
  rw [hrew, Complex.sub_re] at hq
  linarith

private lemma eigenvalues₀_congr {A B : Matrix n n ℂ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin (Fintype.card n)) :
    hA.eigenvalues₀ j = hB.eigenvalues₀ j := by
  subst hAB; rfl

private lemma re_trace_posEigProj_mul_eq {A : Matrix n n ℂ} (hA_psd : A.PosSemidef)
    (hA : A.IsHermitian) (m : ℕ) :
    let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
    let Jpos : Finset n := Finset.univ.filter (fun i => (e.symm i).1 < m ∧ 0 < hA.eigenvalues i)
    let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
    let PE : Matrix n n ℂ := U * Matrix.diagonal (fun i => if i ∈ Jpos then (1 : ℂ) else 0) * star U
    ((PE * A).trace).re = ∑ j : Fin (Fintype.card n), if j.1 < m then hA.eigenvalues₀ j else 0 := by
  intro e Jpos U PE
  have hU_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hA_spec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hnn : ∀ i : n, 0 ≤ hA.eigenvalues i := hA.posSemidef_iff_eigenvalues_nonneg.mp hA_psd
  have hev : ∀ j : Fin (Fintype.card n), hA.eigenvalues (e j) = hA.eigenvalues₀ j := fun j => by
    simp [Matrix.IsHermitian.eigenvalues, e]
  conv_lhs => rw [hA_spec]
  dsimp only [PE]
  rw [conjDiag_mul hU_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul,
    Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjm : j.1 < m
  · rw [ite_eq_left hjm]
    by_cases hpos : 0 < hA.eigenvalues (e j)
    · have hmem : e j ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hjm, hpos⟩
      rw [ite_eq_left hmem, one_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re, hev j]
    · have h0 : hA.eigenvalues (e j) = 0 := le_antisymm (le_of_not_gt hpos) (hnn (e j))
      have hnot : e j ∉ Jpos := fun hm => hpos (Finset.mem_filter.mp hm).2.2
      rw [ite_eq_right hnot, zero_mul, Complex.zero_re, ← hev j, h0]
  · have hnot : e j ∉ Jpos := fun hm => hjm (by simpa using (Finset.mem_filter.mp hm).2.1)
    rw [ite_eq_right hjm, ite_eq_right hnot, zero_mul, Complex.zero_re]

end HermitianSandwichHelpers

section HermitianSandwichMajorization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lemma 5 (Spectral Mirror & Block-Cancellation Projection Bound):**
For any `S ≥ 0`, Hermitian `H` with `S ± H ≥ 0`, and any orthogonal projections `Ep, Em` with
`Ep * Em = 0`, `Re tr(Ep) = rp`, `Re tr(Em) = rm`, and `rp + rm ≤ Fintype.card n`:
`Re tr(Ep (S² - 2 H²)) - Re tr(Em (S² - 2 H²)) ≤ F_{rp + rm}(S²)`. -/
theorem hermitian_sandwich_block_projection_bound {n : Type u} [Fintype n] [DecidableEq n]
    {S H Ep Em : Matrix n n ℂ} (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef)
    (hEph : Ep.IsHermitian) (hEpid : Ep * Ep = Ep)
    (hEmh : Em.IsHermitian) (hEmid : Em * Em = Em)
    (hEpEm : Ep * Em = 0) {rp rm : ℕ}
    (htr_p : (Ep.trace).re = (rp : ℝ)) (htr_m : (Em.trace).re = (rm : ℝ))
    (hr : rp + rm ≤ Fintype.card n) :
    ((Ep * (S * S - (2 : ℂ) • (H * H))).trace).re -
      ((Em * (S * S - (2 : ℂ) • (H * H))).trace).re ≤
      matrixKyFanNorm (S * S) (rp + rm) := by
  have hSh : S.IsHermitian := hS.isHermitian
  set X : Matrix n n ℂ := S * S - (2 : ℂ) • (H * H)
  -- Block trace cancellation on Pperp = 1 - Ep.
  set Pperp : Matrix n n ℂ := 1 - Ep
  set Ssub : Matrix n n ℂ := Pperp * S * Pperp
  set Hsub : Matrix n n ℂ := Pperp * H * Pperp
  have hPperph : Pperp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEph.eq]
  have hPperpid : Pperp * Pperp = Pperp := by
    dsimp only [Pperp]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hEpid]; abel
  have hstep2 : ((Ep * X).trace).re - ((Em * X).trace).re ≤
      ((Ep * (S * S)).trace).re + ((Em * ((2 : ℂ) • (Hsub * Hsub) - Ssub * Ssub)).trace).re := by
    have hcS := block_trace_cancel_step2 hSh hEph hEpid hEmh hEmid hEpEm
    have hcH := block_trace_cancel_step2 hH hEph hEpid hEmh hEmid hEpEm
    dsimp only at hcS hcH
    have hexp_lhs : ((Ep * X).trace).re - ((Em * X).trace).re =
        (((Ep * (S * S)).trace).re - ((Em * (S * S)).trace).re) -
          2 * (((Ep * (H * H)).trace).re - ((Em * (H * H)).trace).re) := by
      have h1 : Ep * X = Ep * (S * S) - (2 : ℂ) • (Ep * (H * H)) := by
        dsimp only [X]; rw [Matrix.mul_sub, Matrix.mul_smul]
      have h2 : Em * X = Em * (S * S) - (2 : ℂ) • (Em * (H * H)) := by
        dsimp only [X]; rw [Matrix.mul_sub, Matrix.mul_smul]
      rw [h1, h2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        Complex.sub_re, Complex.sub_re]
      simp [Complex.mul_re]; ring
    have hexp_rhs : ((Em * ((2 : ℂ) • (Hsub * Hsub) - Ssub * Ssub)).trace).re =
        2 * ((Em * (Hsub * Hsub)).trace).re - ((Em * (Ssub * Ssub)).trace).re := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re]
      simp [Complex.mul_re]
    have hS_le : frobSq (Ep * S * Ep) + frobSq (Ep * S * (Pperp - Em)) ≤ ((Ep * (S * S)).trace).re := by
      have h1 := MatrixInequalities.hermitian_proj_trace_split hSh hEph hPperph hEpid hPperpid
        (by dsimp only [Pperp]; abel)
      have h2 := frobSq_sub_proj_le hSh hEph hEmh hEmid hEpEm
      linarith
    rw [hexp_lhs, hexp_rhs, hcS, hcH]
    linarith [frobSq_nonneg (Ep * H * Ep), frobSq_nonneg (Ep * H * (Pperp - Em))]
  -- Compressed sandwich Douglas factorization + spectral mirror + Hermitian Ky Fan trace bound.
  have hSsub_psd : Ssub.PosSemidef := by
    have : Ssub = Pperpᴴ * S * Pperp := by rw [hPperph.eq]
    rw [this]; exact hS.conjTranspose_mul_mul_same Pperp
  have hHsub_h : Hsub.IsHermitian := by
    rw [Matrix.IsHermitian]
    calc (Pperp * H * Pperp)ᴴ = Pperpᴴ * (Pperp * H)ᴴ := Matrix.conjTranspose_mul (Pperp * H) Pperp
      _ = Pperpᴴ * (Hᴴ * Pperpᴴ) := by rw [Matrix.conjTranspose_mul Pperp H]
      _ = Pperp * (H * Pperp) := by rw [hPperph.eq, hH.eq]
      _ = Pperp * H * Pperp := (Matrix.mul_assoc Pperp H Pperp).symm
  have hsub_plus : (Ssub + Hsub).PosSemidef := by
    have : Ssub + Hsub = Pperpᴴ * (S + H) * Pperp := by
      rw [hPperph.eq, Matrix.mul_add, Matrix.add_mul]
    rw [this]; exact hplus.conjTranspose_mul_mul_same Pperp
  have hsub_minus : (Ssub - Hsub).PosSemidef := by
    have : Ssub - Hsub = Pperpᴴ * (S - H) * Pperp := by
      dsimp only [Ssub, Hsub]
      calc Pperp * S * Pperp - Pperp * H * Pperp
          = (Pperp * S - Pperp * H) * Pperp := (Matrix.sub_mul _ _ _).symm
        _ = Pperp * (S - H) * Pperp := by rw [← Matrix.mul_sub]
        _ = Pperpᴴ * (S - H) * Pperp := by rw [hPperph.eq]
    rw [this]; exact hminus.conjTranspose_mul_mul_same Pperp
  obtain ⟨Rs, Ts, hRsh, _hTsh, hRs2, hTs_contr, hRsTsRs⟩ :=
    hermitian_sandwich_douglas_factorization hSsub_psd hHsub_h hsub_plus hsub_minus
  have hMsub_h : ((2 : ℂ) • (Hsub * Hsub) - Ssub * Ssub).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul Hsub Hsub, Matrix.conjTranspose_mul Ssub Ssub,
      hHsub_h.eq, hSsub_psd.isHermitian.eq]
    simp
  have hSsub2_h : (Ssub * Ssub).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hSsub_psd.isHermitian.eq]
  have hmirror : ∀ j : Fin (Fintype.card n), hMsub_h.eigenvalues₀ j ≤ hSsub2_h.eigenvalues₀ j := fun j => by
    have hH2 : (Rs * Ts * Rs)ᴴ * (Rs * Ts * Rs) = Hsub * Hsub := by rw [hRsTsRs, hHsub_h.eq]
    have hM_eq : (2 : ℂ) • ((Rs * Ts * Rs)ᴴ * (Rs * Ts * Rs)) - (Rs * Rs) * (Rs * Rs) =
        (2 : ℂ) • (Hsub * Hsub) - Ssub * Ssub := by rw [hH2, hRs2]
    have hS2_eq : (Rs * Rs) * (Rs * Rs) = Ssub * Ssub := by rw [hRs2]
    have hM' : ((2 : ℂ) • ((Rs * Ts * Rs)ᴴ * (Rs * Ts * Rs)) - (Rs * Rs) * (Rs * Rs)).IsHermitian :=
      hM_eq.symm ▸ hMsub_h
    have hS2' : ((Rs * Rs) * (Rs * Rs)).IsHermitian := hS2_eq.symm ▸ hSsub2_h
    rw [eigenvalues₀_congr hM_eq.symm hMsub_h hM' j, eigenvalues₀_congr hS2_eq.symm hSsub2_h hS2' j]
    exact mirror_eigenvalues₀_le hRsh hTs_contr hM' hS2' j
  have hstep34 : ((Em * ((2 : ℂ) • (Hsub * Hsub) - Ssub * Ssub)).trace).re ≤
      ∑ j : Fin (Fintype.card n), if j.1 < rm then hSsub2_h.eigenvalues₀ j else 0 := by
    refine (re_trace_proj_mul_le_sum_eigenvalues₀ hEmh hEmid htr_m hMsub_h).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact hmirror j
    · exact le_rfl
  -- Positive eigenprojection `PE` of `Ssub²` orthogonal to `Ep`, compression dominance, global cap.
  let eSub : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hSsub2_psd : (Ssub * Ssub).PosSemidef := by
    have : Ssub * Ssub = Ssubᴴ * Ssub := by rw [hSsub_psd.isHermitian.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Ssub
  let Jpos : Finset n := Finset.univ.filter (fun i => (eSub.symm i).1 < rm ∧ 0 < hSsub2_h.eigenvalues i)
  set US : Matrix n n ℂ := (hSsub2_h.eigenvectorUnitary : Matrix n n ℂ)
  have hUS_mul : star US * US = 1 := Unitary.star_mul_self_of_mem hSsub2_h.eigenvectorUnitary.2
  have hSsub2_spec : Ssub * Ssub = US * Matrix.diagonal (RCLike.ofReal ∘ hSsub2_h.eigenvalues) * star US := by
    simpa [US, Unitary.conjStarAlgAut_apply] using hSsub2_h.spectral_theorem
  let PE : Matrix n n ℂ := US * Matrix.diagonal (fun i => if i ∈ Jpos then (1 : ℂ) else 0) * star US
  have hPEh : PE.IsHermitian := conjDiag_isHermitian US _ fun i => by split_ifs <;> simp
  have hPEid : PE * PE = PE := conjDiag_indicator_mul_self hUS_mul Jpos
  have hEpPE : Ep * PE = 0 := by
    have hEpSsub : Ep * (Ssub * Ssub) = 0 := by
      have hEpPperp : Ep * Pperp = 0 := by
        dsimp only [Pperp]; rw [Matrix.mul_sub, Matrix.mul_one, hEpid, sub_self]
      dsimp only [Ssub]
      calc Ep * (Pperp * S * Pperp * (Pperp * S * Pperp))
          = (Ep * Pperp) * (S * Pperp * (Pperp * S * Pperp)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hEpPperp, Matrix.zero_mul]
    have hEpUS : Ep * (US * Matrix.diagonal (fun i => if i ∈ Jpos then (1 : ℂ) else 0)) = 0 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hb : b ∈ Jpos
      · have hpos : 0 < hSsub2_h.eigenvalues b := (Finset.mem_filter.mp hb).2.2
        have heig : (Ssub * Ssub) *ᵥ US.col b = (hSsub2_h.eigenvalues b : ℂ) • US.col b := by
          have h1 : (Ssub * Ssub) * US = US * Matrix.diagonal (RCLike.ofReal ∘ hSsub2_h.eigenvalues) := by
            conv_lhs => rw [hSsub2_spec]
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hUS_mul, Matrix.mul_one]
          ext c
          have hc := congrFun (congrFun h1 c) b
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
            RCLike.ofReal_eq_complex_ofReal] at hc
          simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [hc, mul_comm]
        have hzero : (hSsub2_h.eigenvalues b : ℂ) • (Ep *ᵥ US.col b) = 0 := by
          rw [← Matrix.mulVec_smul, ← heig, Matrix.mulVec_mulVec, hEpSsub, Matrix.zero_mulVec]
        have hEpcol : Ep *ᵥ US.col b = 0 :=
          (smul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hpos.ne')
        have hrow := congrFun hEpcol a
        have hrew : ∑ x : n, Ep a x * ∑ y : n, US x y * (if y = b then if y ∈ Jpos then (1 : ℂ) else 0 else 0) =
            (Ep *ᵥ US.col b) a := by
          simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single b]
          · simp [hb]
          · intro y _ hyb; simp [hyb]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [hrew, hrow]; rfl
      · refine Finset.sum_eq_zero fun x _ => ?_
        have : ∑ y : n, US x y * (if y = b then if y ∈ Jpos then (1 : ℂ) else 0 else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by by_cases hyb : y = b <;> simp [hyb, hb]
        rw [this, mul_zero]
    dsimp only [PE]
    calc Ep * (US * Matrix.diagonal (fun i => if i ∈ Jpos then (1 : ℂ) else 0) * star US)
        = (Ep * (US * Matrix.diagonal (fun i => if i ∈ Jpos then (1 : ℂ) else 0))) * star US := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hEpUS, Matrix.zero_mul]
  have hPEEp : PE * Ep = 0 := by
    have := congrArg Matrix.conjTranspose hEpPE
    rwa [Matrix.conjTranspose_mul, hEph.eq, hPEh.eq, Matrix.conjTranspose_zero] at this
  have htr_PE_Ssub2 : ((PE * (Ssub * Ssub)).trace).re =
      ∑ j : Fin (Fintype.card n), if j.1 < rm then hSsub2_h.eigenvalues₀ j else 0 :=
    re_trace_posEigProj_mul_eq hSsub2_psd hSsub2_h rm
  have hcomp_dom : ((PE * (Ssub * Ssub)).trace).re ≤ ((PE * (S * S)).trace).re :=
    compression_trace_dom hSh hEph hEpid hPEh hPEid hEpPE
  have hPtot_h : (Ep + PE).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hEph.eq, hPEh.eq]
  have hPtot_id : (Ep + PE) * (Ep + PE) = Ep + PE := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hEpid, hPEid, hEpPE, hPEEp]; abel
  have htr_PE : (PE.trace).re = (Jpos.card : ℝ) := re_trace_conjDiag_indicator hUS_mul Jpos
  have htr_tot : ((Ep + PE).trace).re = ((rp + Jpos.card : ℕ) : ℝ) := by
    rw [Matrix.trace_add, Complex.add_re, htr_p, htr_PE]; push_cast; rfl
  have hJ_le : Jpos.card ≤ rm := by
    have hsub : Jpos ⊆ Finset.univ.filter (fun i : n => (eSub.symm i).1 < rm) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    refine (Finset.card_le_card hsub).trans ?_
    have hcard_le : (Finset.univ.filter (fun i : n => (eSub.symm i).1 < rm)).card ≤
        (Finset.range rm).card :=
      Finset.card_le_card_of_injOn (fun i => (eSub.symm i).1)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun a _ b _ h => eSub.symm.injective (Fin.ext h))
    simpa [Finset.card_range] using hcard_le
  have hS2_psd : (S * S).PosSemidef := by
    have : S * S = Sᴴ * S := by rw [hSh.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self S
  have hS2_h : (S * S).IsHermitian := hS2_psd.isHermitian
  have hcap := re_trace_proj_mul_le_sum_eigenvalues₀ hPtot_h hPtot_id htr_tot hS2_h
  have hS2_nn₀ : ∀ j : Fin (Fintype.card n), 0 ≤ hS2_h.eigenvalues₀ j := fun j => by
    let e2 : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
    have : hS2_h.eigenvalues (e2 j) = hS2_h.eigenvalues₀ j := by simp [Matrix.IsHermitian.eigenvalues, e2]
    rw [← this]; exact hS2_h.posSemidef_iff_eigenvalues_nonneg.mp hS2_psd (e2 j)
  have hKF_S2 : ∑ j : Fin (Fintype.card n), (if j.1 < rp + Jpos.card then hS2_h.eigenvalues₀ j else 0) ≤
      matrixKyFanNorm (S * S) (rp + rm) := by
    have hmono : ∑ j : Fin (Fintype.card n), (if j.1 < rp + Jpos.card then hS2_h.eigenvalues₀ j else 0) ≤
        ∑ j : Fin (Fintype.card n), (if j.1 < rp + rm then hS2_h.eigenvalues₀ j else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · omega
      · exact hS2_nn₀ j
      · exact le_rfl
    refine hmono.trans_eq ?_
    rw [matrixKyFanNorm_eq_sum]
    have hsplit : ∑ j : Fin (Fintype.card n), (if j.1 < rp + rm then hS2_h.eigenvalues₀ j else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.1 < rp + rm), hS2_h.eigenvalues₀ j := by
      rw [Finset.sum_filter]
    rw [hsplit]
    refine Finset.sum_bij (fun j _ => j.1)
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun r' hr' => ⟨⟨r', lt_of_lt_of_le (Finset.mem_range.mp hr') hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr'⟩, rfl⟩)
      (fun j _ => (matrixSingularValue_eq_eigenvalues₀_of_posSemidef hS2_psd j).symm)
  have htot_split : (((Ep + PE) * (S * S)).trace).re =
      ((Ep * (S * S)).trace).re + ((PE * (S * S)).trace).re := by
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  linarith

/-- **Theorem 2 :**
For any `S ≥ 0` and Hermitian `H` with `S ± H ≥ 0`, every `k ≤ Fintype.card n` satisfies
`F_k(S² - 2 H²) ≤ F_k(S²)`. -/
theorem hermitian_sandwich_kyFan_le {n : Type u} [Fintype n] [DecidableEq n] {S H : Matrix n n ℂ}
    (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    matrixKyFanNorm (S * S - (2 : ℂ) • (H * H)) k ≤ matrixKyFanNorm (S * S) k := by
  have hSh : S.IsHermitian := hS.isHermitian
  set X : Matrix n n ℂ := S * S - (2 : ℂ) • (H * H)
  have hXh : X.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [X]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hSh.eq, hH.eq]
    simp
  have heigX : ∀ i : n, ((matToCLM X)† ∘L matToCLM X) (hXh.eigenvectorBasis i) =
      ((hXh.eigenvalues i ^ 2 : ℝ) : ℂ) • hXh.eigenvectorBasis i := fun i => by
    rw [← matToCLM_conjTranspose, ← matToCLM_mul, hXh.eq]
    ext a
    rw [matToCLM_apply, ← Matrix.mulVec_mulVec, hXh.mulVec_eigenvectorBasis i, Matrix.mulVec_smul,
      hXh.mulVec_eigenvectorBasis i, smul_smul]
    simp only [PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  obtain ⟨eX, _, hltX, _⟩ := exists_equiv_singularValue_eq_sqrt_of_eigenbasis
    (matToCLM X) hXh.eigenvectorBasis (fun i => hXh.eigenvalues i ^ 2) (fun _ => sq_nonneg _) heigX
  have hsvX : ∀ j : Fin (Fintype.card n), matrixSingularValue X j.1 = |hXh.eigenvalues (eX j)| := fun j => by
    change singularValue (matToCLM X) j.1 = _
    rw [hltX j.1 j.2, Real.sqrt_sq_eq_abs]
  set UX : Matrix n n ℂ := (hXh.eigenvectorUnitary : Matrix n n ℂ)
  have hUX_mul : star UX * UX = 1 := Unitary.star_mul_self_of_mem hXh.eigenvectorUnitary.2
  have hX_spec : X = UX * Matrix.diagonal (RCLike.ofReal ∘ hXh.eigenvalues) * star UX := by
    simpa [UX, Unitary.conjStarAlgAut_apply] using hXh.spectral_theorem
  let Ipos : Finset n := Finset.univ.filter (fun i => (eX.symm i).1 < k ∧ 0 ≤ hXh.eigenvalues i)
  let Ineg : Finset n := Finset.univ.filter (fun i => (eX.symm i).1 < k ∧ hXh.eigenvalues i < 0)
  let Pp : Matrix n n ℂ := UX * Matrix.diagonal (fun i => if i ∈ Ipos then (1 : ℂ) else 0) * star UX
  let Pm : Matrix n n ℂ := UX * Matrix.diagonal (fun i => if i ∈ Ineg then (1 : ℂ) else 0) * star UX
  have hPph : Pp.IsHermitian := conjDiag_isHermitian UX _ fun i => by split_ifs <;> simp
  have hPmh : Pm.IsHermitian := conjDiag_isHermitian UX _ fun i => by split_ifs <;> simp
  have hPpid : Pp * Pp = Pp := conjDiag_indicator_mul_self hUX_mul Ipos
  have hPmid : Pm * Pm = Pm := conjDiag_indicator_mul_self hUX_mul Ineg
  have hPpPm : Pp * Pm = 0 := by
    dsimp only [Pp, Pm]; rw [conjDiag_mul hUX_mul]
    have hd : (fun i : n => (if i ∈ Ipos then (1 : ℂ) else 0) * (if i ∈ Ineg then (1 : ℂ) else 0)) = 0 := by
      funext i; simp only [Pi.zero_apply]; split_ifs with h1 h2
      · exfalso; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
      all_goals simp
    rw [hd]; simp
  have hcard_sum : Ipos.card + Ineg.card = k := by
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Ipos ∪ Ineg = Finset.univ.filter (fun i : n => (eX.symm i).1 < k) := by
      ext i; simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt 0 (hXh.eigenvalues i) with hge | hlt
        · exact Or.inl ⟨h, hge⟩
        · exact Or.inr ⟨h, hlt⟩
    rw [hunion]
    have hbij : (Finset.univ.filter (fun i : n => (eX.symm i).1 < k)).card = (Finset.range k).card :=
      Finset.card_bij (fun i _ => (eX.symm i).1)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun a _ b _ h => eX.symm.injective (Fin.ext h))
        (fun r hr => ⟨eX ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hr]⟩, by simp⟩)
    rw [hbij, Finset.card_range]
  have htr_Pp : (Pp.trace).re = (Ipos.card : ℝ) := re_trace_conjDiag_indicator hUX_mul Ipos
  have htr_Pm : (Pm.trace).re = (Ineg.card : ℝ) := re_trace_conjDiag_indicator hUX_mul Ineg
  have hKF_eq : matrixKyFanNorm X k = ((Pp * X).trace).re - ((Pm * X).trace).re := by
    have h1 : ((Pp * X).trace).re = ∑ i ∈ Ipos, hXh.eigenvalues i := by
      conv_lhs => rw [hX_spec]
      dsimp only [Pp]
      rw [conjDiag_mul hUX_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUX_mul,
        Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      have hre : ∑ i : n, ((if i ∈ Ipos then (1 : ℂ) else 0) * (RCLike.ofReal ∘ hXh.eigenvalues) i).re =
          ∑ i : n, if i ∈ Ipos then hXh.eigenvalues i else 0 :=
        Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hre, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : -((Pm * X).trace).re = ∑ i ∈ Ineg, (-hXh.eigenvalues i) := by
      conv_lhs => rw [hX_spec]
      dsimp only [Pm]
      rw [conjDiag_mul hUX_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUX_mul,
        Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
      have hre : ∑ i : n, -((if i ∈ Ineg then (1 : ℂ) else 0) * (RCLike.ofReal ∘ hXh.eigenvalues) i).re =
          ∑ i : n, if i ∈ Ineg then -hXh.eigenvalues i else 0 :=
        Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hre, Finset.sum_ite_mem, Finset.univ_inter]
    rw [sub_eq_add_neg, h1, h2, matrixKyFanNorm_eq_sum]
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1' h2' => by linarith
    have hsum_abs : ∑ i ∈ Ipos, hXh.eigenvalues i + ∑ i ∈ Ineg, (-hXh.eigenvalues i) =
        ∑ i ∈ Ipos ∪ Ineg, |hXh.eigenvalues i| := by
      rw [Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => (abs_of_nonneg (Finset.mem_filter.mp hi).2.2).symm
      · refine Finset.sum_congr rfl fun i hi => (abs_of_neg (Finset.mem_filter.mp hi).2.2).symm
    rw [hsum_abs]
    refine Finset.sum_bij (fun r hr => eX ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩)
      (fun r hr => by
        have hlt : r < k := Finset.mem_range.mp hr
        rcases le_or_gt 0 (hXh.eigenvalues (eX ⟨r, lt_of_lt_of_le hlt hk⟩)) with hge | hneg
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlt, hge]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlt, hneg]⟩))
      (fun a _ b _ h => congrArg Fin.val (eX.injective h))
      (fun i hi => by
        have hlt : (eX.symm i).1 < k := by
          rcases Finset.mem_union.mp hi with hp | hm
          · exact (Finset.mem_filter.mp hp).2.1
          · exact (Finset.mem_filter.mp hm).2.1
        exact ⟨(eX.symm i).1, Finset.mem_range.mpr hlt, by simp⟩)
      (fun r hr => hsvX ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩)
  rw [hKF_eq]
  have hbound := hermitian_sandwich_block_projection_bound hS hH hplus hminus
    hPph hPpid hPmh hPmid hPpPm htr_Pp htr_Pm (by omega)
  simpa only [hcard_sum] using hbound

/-- **Theorem 2 Corollary (All-`S_p` Bounded Hermitian Sandwich Inequality, `p ≥ 1`):**
For any `S ≥ 0`, Hermitian `H` with `S ± H ≥ 0`, and any `p ≥ 1`:
`‖S² - 2 H²‖_{S_p}^p ≤ ‖S²‖_{S_p}^p`. -/
theorem hermitian_sandwich_schatten_rpow_le {n : Type u} [Fintype n] [DecidableEq n] {S H : Matrix n n ℂ}
    (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) :
    matrixSchattenNorm p (S * S - (2 : ℂ) • (H * H)) ^ p ≤
      matrixSchattenNorm p (S * S) ^ p :=
  fan_dominance_schatten_rpow
    (fun _ hk => hermitian_sandwich_kyFan_le hS hH hplus hminus hk) hp

/-- **Theorem 2(i) (Universal Ky Fan Weak Majorization & All-`S_p` Hermitian Sandwich Dominance):**
For every finite `n`, PSD `S`, and Hermitian `H` with `S ± H ≥ 0`:
(1) `F_k(S² - 2 H²) ≤ F_k(S²)` for all `k ≤ Fintype.card n`;
(2) `‖S² - 2 H²‖_{S_p}^p ≤ ‖S²‖_{S_p}^p` for all `p ≥ 1`. -/
theorem hermitian_sandwich_kyFan_and_schatten_le {n : Type u} [Fintype n] [DecidableEq n]
    {S H : Matrix n n ℂ} (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hplus : (S + H).PosSemidef) (hminus : (S - H).PosSemidef) :
    (∀ {k : ℕ}, k ≤ Fintype.card n →
      matrixKyFanNorm (S * S - (2 : ℂ) • (H * H)) k ≤ matrixKyFanNorm (S * S) k) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      matrixSchattenNorm p (S * S - (2 : ℂ) • (H * H)) ^ p ≤ matrixSchattenNorm p (S * S) ^ p) :=
  ⟨fun hk => hermitian_sandwich_kyFan_le hS hH hplus hminus hk,
   fun hp => hermitian_sandwich_schatten_rpow_le hS hH hplus hminus hp⟩

end HermitianSandwichMajorization

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Universal Ky Fan weak majorization & `S_3` bound on the sharp `d = 2`
boundary sandwich `S = diag(3, 1)`, `H = [[0, √3], [√3, 0]]` where entrywise `s_2` fails (`3 > 1`)
while Fan dominance holds (`‖S² - 2H²‖_3^3 = 3^3 + 5^3 = 152 ≤ 730 = 9^3 + 1^3 = ‖S²‖_3^3`). -/
example :
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, 1]
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt 3 : ℂ); (Real.sqrt 3 : ℂ), 0]
    matrixSchattenNorm 3 (S * S - (2 : ℂ) • (H * H)) ^ (3 : ℝ) ≤
      matrixSchattenNorm 3 (S * S) ^ (3 : ℝ) := by
  intro S H
  have hw := MatrixInequalities.thm2_entrywise_s2_counterexample
  dsimp only at hw
  have hS : S.PosSemidef := by
    have hfac : S = !![(Real.sqrt 3 : ℂ), 0; 0, 1]ᴴ * !![(Real.sqrt 3 : ℂ), 0; 0, 1] := by
      have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsq]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.conjTranspose_apply]
  exact hermitian_sandwich_schatten_rpow_le hS hH hw.1 hw.2.1 (by norm_num)

end MatrixInequalities.LibF
