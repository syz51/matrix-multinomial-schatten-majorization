import Solution
import Headline

/-! # Table A — Original Comparator-Checked Theorems (8 declarations) -/

-- Pillar 1 (comparator-multinomial.json, 3 theorems)
#print axioms MatrixInequalities.noncommutative_trinomial_eight_ninths_sharp_psd
#print axioms MatrixInequalities.multinomial4_13_16_sharp_psd
#print axioms MatrixInequalities.planar_mgon_ordered_multinomial_exact

-- Pillar 2 (comparator-schatten.json, 5 theorems)
#print axioms MatrixInequalities.LibF.hermitian_sandwich_block_projection_bound
#print axioms MatrixInequalities.LibF.hermitian_sandwich_kyFan_and_schatten_le
#print axioms MatrixInequalities.mirror_eigenvalues₀_le_psd
#print axioms MatrixInequalities.contraction_parallelogram_all_sp_psd
#print axioms MatrixInequalities.schatten_boundary_counterexamples

/-! # Elementary Raw-Mathlib Showcase (`Headline.lean`, 4 theorems) -/

#print axioms MatrixInequalities.Headline.elementary_trinomial_eight_ninths
#print axioms MatrixInequalities.Headline.elementary_multinomial4_thirteen_sixteenths
#print axioms MatrixInequalities.Headline.elementary_contraction_parallelogram_all_sp
#print axioms MatrixInequalities.Headline.elementary_hermitian_sandwich_all_sp_and_mirror

/-! # Table B — Known Classical Prerequisites Formalized for Completeness -/

#print axioms MatrixInequalities.psd_sum_douglas_factorization
#print axioms MatrixInequalities.LibF.re_trace_proj_mul_le_sum_eigenvalues₀
#print axioms MatrixInequalities.LibF.fan_dominance_schatten_rpow
#print axioms MatrixInequalities.LibF.mccarthy_clarkson_midpoint_ge_two
#print axioms MatrixInequalities.LibF.mccarthy_clarkson_strong_le_two
#print axioms MatrixInequalities.LibF.eigenvalues₀_le_of_subspace
