import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Exact Integer 11-Orbit `13/16` 4-Matrix Quartic Multinomial NC-SOS 

Closes the (`25/32 -> 13/16`) 4-matrix quartic multinomial gap sharply for **all**
matrix dimensions `d ≥ 1` (`Fintype n`), unconditionally.

Main theorems (zero `sorry`, standard axioms only):
1. `multinomial4_exact_13_16_integer_identity`: Exact 11-orbit integer PSD-weighted cyclic
   trace NC-SOS identity expressing `16 * M4 A0 A1 A2 A3 - 13 * tr4 S S S S` as a nonnegative
   integer linear combination of 33 squared Frobenius norms for arbitrary `A_k = R_k R_kᴴ`.
2. `multinomial4_13_16_bound`: Sharp all-`d` inequality `(13 / 16) * Re tr(S^4) ≤ M4 A0 A1 A2 A3`.
3. `multinomial4_planar_4gon_sharpness`: Concrete `2 × 2` planar 4-gon PSD witness attaining
   exact equality `M4 = (13 / 16) * Re tr(S^4)` (`26 = (13 / 16) * 32`).
-/

open scoped Matrix BigOperators

namespace MatrixInequalities

section Multinomial4ExactNCSOS

variable {n : Type*} [Fintype n]

/-- Squared Frobenius norm `‖M‖_F² = Re tr(Mᴴ M)` on `Matrix n n ℂ`. -/
noncomputable def m4FrobSq (M : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (Mᴴ * M)).re

lemma m4FrobSq_nonneg (M : Matrix n n ℂ) : 0 ≤ m4FrobSq M := by
  unfold m4FrobSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have h : (star (M j i) * M j i).re = (M j i).re * (M j i).re + (M j i).im * (M j i).im := by
    simp [Complex.mul_re]
  rw [h]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Real part of the trace of a cyclic product of 4 complex matrices. -/
noncomputable def m4Tr4 (X Y Z W : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (X * Y * Z * W)).re

/-- 4-matrix quartic multinomial functional `M₄(A, B, C, D)`. -/
noncomputable def m4Multinomial (A B C D : Matrix n n ℂ) : ℝ :=
  m4Tr4 A A A A + m4Tr4 B B B B + m4Tr4 C C C C + m4Tr4 D D D D
  + 4 * (m4Tr4 A A A B + m4Tr4 A A A C + m4Tr4 A A A D
       + m4Tr4 B B B C + m4Tr4 B B B D + m4Tr4 A B B B
       + m4Tr4 C C C D + m4Tr4 A C C C + m4Tr4 B C C C
       + m4Tr4 A D D D + m4Tr4 B D D D + m4Tr4 C D D D)
  + 6 * (m4Tr4 A A B B + m4Tr4 A A C C + m4Tr4 A A D D
       + m4Tr4 B B C C + m4Tr4 B B D D + m4Tr4 C C D D)
  + 12 * (m4Tr4 A A B C + m4Tr4 A A B D + m4Tr4 A A C D
        + m4Tr4 A B B C + m4Tr4 A B B D + m4Tr4 B B C D
        + m4Tr4 A B C C + m4Tr4 A C C D + m4Tr4 B C C D
        + m4Tr4 A B D D + m4Tr4 A C D D + m4Tr4 B C D D)
  + 24 * m4Tr4 A B C D

/-- Matrix commutator `[X, Y] = X Y - Y X`. -/
def m4Comm (X Y : Matrix n n ℂ) : Matrix n n ℂ := X * Y - Y * X

private lemma m4FrobSq_psd_quad (Rp Rq X : Matrix n n ℂ) (hX : Xᴴ = X) :
    m4FrobSq (Rpᴴ * X * Rq) = m4Tr4 (Rp * Rpᴴ) X (Rq * Rqᴴ) X := by
  unfold m4FrobSq m4Tr4
  refine congrArg Complex.re ?_
  have h1 : (Rpᴴ * X * Rq)ᴴ * (Rpᴴ * X * Rq) = Rqᴴ * X * (Rp * Rpᴴ) * X * Rq := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX, Matrix.mul_assoc]
  rw [h1]
  have hcyc : Matrix.trace (Rqᴴ * X * (Rp * Rpᴴ) * X * Rq) =
      Matrix.trace (Rq * (Rqᴴ * X * (Rp * Rpᴴ) * X)) := Matrix.trace_mul_comm _ Rq
  rw [hcyc]
  have hcyc2 : Matrix.trace (Rq * (Rqᴴ * X * (Rp * Rpᴴ) * X)) =
      Matrix.trace (((Rp * Rpᴴ) * X) * ((Rq * Rqᴴ) * X)) := by
    have hassoc : Rq * (Rqᴴ * X * (Rp * Rpᴴ) * X) = ((Rq * Rqᴴ) * X) * ((Rp * Rpᴴ) * X) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
  rw [hcyc2]
  simp only [Matrix.mul_assoc]

private lemma m4Tr4_cyc (X Y Z W : Matrix n n ℂ) : m4Tr4 X Y Z W = m4Tr4 Y Z W X := by
  unfold m4Tr4
  refine congrArg Complex.re ?_
  have : X * Y * Z * W = X * (Y * Z * W) := by simp [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm]

private lemma m4Tr4_rev (X Y Z W : Matrix n n ℂ)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (hZ : Zᴴ = Z) (hW : Wᴴ = W) :
    m4Tr4 X Y Z W = m4Tr4 W Z Y X := by
  unfold m4Tr4
  have hconj : (Matrix.trace (X * Y * Z * W)).re = (Matrix.trace ((X * Y * Z * W)ᴴ)).re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [hconj]
  simp only [Matrix.conjTranspose_mul, hX, hY, hZ, hW, Matrix.mul_assoc]

private lemma m4FrobSq_comm_herm (X Y : Matrix n n ℂ) (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    m4FrobSq (m4Comm X Y) = 2 * m4Tr4 X X Y Y - 2 * m4Tr4 X Y X Y := by
  have c1 : m4Tr4 Y X X Y = m4Tr4 X X Y Y := m4Tr4_cyc Y X X Y
  have c2 : m4Tr4 X Y Y X = m4Tr4 X X Y Y := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have c3 : m4Tr4 Y X Y X = m4Tr4 X Y X Y := m4Tr4_cyc Y X Y X
  unfold m4FrobSq m4Comm
  have hch : (X * Y - Y * X)ᴴ = -(X * Y - Y * X) := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX, hY]
  rw [hch]
  have hexp : (-(X * Y - Y * X)) * (X * Y - Y * X) =
      Y * X * X * Y + X * Y * Y * X - Y * X * Y * X - X * Y * X * Y := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
  unfold m4Tr4 at c1 c2 c3 ⊢
  linarith

private lemma m4Tr4_add_1 (X1 X2 Y Z W : Matrix n n ℂ) :
    m4Tr4 (X1 + X2) Y Z W = m4Tr4 X1 Y Z W + m4Tr4 X2 Y Z W := by
  unfold m4Tr4; simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma m4Tr4_sub_1 (X1 X2 Y Z W : Matrix n n ℂ) :
    m4Tr4 (X1 - X2) Y Z W = m4Tr4 X1 Y Z W - m4Tr4 X2 Y Z W := by
  unfold m4Tr4; simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma m4Tr4_add_2 (X Y1 Y2 Z W : Matrix n n ℂ) :
    m4Tr4 X (Y1 + Y2) Z W = m4Tr4 X Y1 Z W + m4Tr4 X Y2 Z W := by
  unfold m4Tr4; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma m4Tr4_sub_2 (X Y1 Y2 Z W : Matrix n n ℂ) :
    m4Tr4 X (Y1 - Y2) Z W = m4Tr4 X Y1 Z W - m4Tr4 X Y2 Z W := by
  unfold m4Tr4; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma m4Tr4_smul_2 (c : ℝ) (X Y Z W : Matrix n n ℂ) :
    m4Tr4 X ((c : ℂ) • Y) Z W = c * m4Tr4 X Y Z W := by
  unfold m4Tr4; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

private lemma m4Tr4_add_3 (X Y Z1 Z2 W : Matrix n n ℂ) :
    m4Tr4 X Y (Z1 + Z2) W = m4Tr4 X Y Z1 W + m4Tr4 X Y Z2 W := by
  unfold m4Tr4; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma m4Tr4_sub_3 (X Y Z1 Z2 W : Matrix n n ℂ) :
    m4Tr4 X Y (Z1 - Z2) W = m4Tr4 X Y Z1 W - m4Tr4 X Y Z2 W := by
  unfold m4Tr4; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma m4Tr4_add_4 (X Y Z W1 W2 : Matrix n n ℂ) :
    m4Tr4 X Y Z (W1 + W2) = m4Tr4 X Y Z W1 + m4Tr4 X Y Z W2 := by
  unfold m4Tr4; simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma m4Tr4_sub_4 (X Y Z W1 W2 : Matrix n n ℂ) :
    m4Tr4 X Y Z (W1 - W2) = m4Tr4 X Y Z W1 - m4Tr4 X Y Z W2 := by
  unfold m4Tr4; simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma m4Tr4_smul_4 (c : ℝ) (X Y Z W : Matrix n n ℂ) :
    m4Tr4 X Y Z ((c : ℂ) • W) = c * m4Tr4 X Y Z W := by
  unfold m4Tr4; simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma m4FrobSq_opp_combo (c : ℝ) (P Q R T : Matrix n n ℂ) :
    let K1 := m4Comm P R
    let K2 := m4Comm (P - R) (Q + T)
    m4FrobSq ((c : ℂ) • K1 + K2) =
      c ^ 2 * m4FrobSq K1 + m4FrobSq K2 + 2 * c * (Matrix.trace (K1ᴴ * K2)).re := by
  intro K1 K2
  unfold m4FrobSq
  have hexp : ((c : ℂ) • K1 + K2)ᴴ * ((c : ℂ) • K1 + K2) =
      ((c ^ 2 : ℝ) : ℂ) • (K1ᴴ * K1) + K2ᴴ * K2 + (c : ℂ) • (K1ᴴ * K2) + (c : ℂ) • (K2ᴴ * K1) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  have hsym : (Matrix.trace (K2ᴴ * K1)).re = (Matrix.trace (K1ᴴ * K2)).re := by
    have h1 : (Matrix.trace (K2ᴴ * K1)).re = (Matrix.trace ((K2ᴴ * K1)ᴴ)).re := by
      rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hsym]; ring

private lemma m4Trace_comm_inner_re (P Q R T : Matrix n n ℂ) (hP : Pᴴ = P) (hR : Rᴴ = R) :
    (Matrix.trace ((m4Comm P R)ᴴ * m4Comm (P - R) (Q + T))).re =
      m4Tr4 R P P Q + m4Tr4 R P P T - m4Tr4 R P R Q - m4Tr4 R P R T
      - m4Tr4 R P Q P + m4Tr4 R P Q R - m4Tr4 R P T P + m4Tr4 R P T R
      - m4Tr4 P R P Q - m4Tr4 P R P T + m4Tr4 P R R Q + m4Tr4 P R R T
      + m4Tr4 P R Q P - m4Tr4 P R Q R + m4Tr4 P R T P - m4Tr4 P R T R := by
  have hch : (m4Comm P R)ᴴ = R * P - P * R := by
    unfold m4Comm; simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP, hR]
  rw [hch]
  unfold m4Comm m4Tr4
  have hexp : (R * P - P * R) * ((P - R) * (Q + T) - (Q + T) * (P - R)) =
      R * P * P * Q + R * P * P * T - R * P * R * Q - R * P * R * T
      - R * P * Q * P + R * P * Q * R - R * P * T * P + R * P * T * R
      - P * R * P * Q - P * R * P * T + P * R * R * Q + P * R * R * T
      + P * R * Q * P - P * R * Q * R + P * R * T * P - P * R * T * R := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]

/-- **Exact Integer `13/16` 4-Matrix Quartic Multinomial NC-SOS Identity (All `d ≥ 1`):**
Decomposes `16 * M₄(A₀, A₁, A₂, A₃) - 13 * Re tr((A₀ + A₁ + A₂ + A₃)⁴)` for `A_k = R_k R_kᴴ`
into 33 squared Frobenius norms across 11 `D₄`-symmetric integer-weighted orbits. -/
theorem multinomial4_exact_13_16_integer_identity (R0 R1 R2 R3 : Matrix n n ℂ) :
    let A0 := R0 * R0ᴴ
    let A1 := R1 * R1ᴴ
    let A2 := R2 * R2ᴴ
    let A3 := R3 * R3ᴴ
    let S := A0 + A1 + A2 + A3
    16 * m4Multinomial A0 A1 A2 A3 - 13 * m4Tr4 S S S S =
      18 * m4FrobSq (m4Comm (A0 + A2) (A1 + A3))
      + 10 * m4FrobSq (((2 : ℝ) : ℂ) • m4Comm A0 A2 + m4Comm (A0 - A2) (A1 + A3))
      + 1  * m4FrobSq (((4 : ℝ) : ℂ) • m4Comm A0 A2 + m4Comm (A0 - A2) (A1 + A3))
      + 10 * m4FrobSq (((2 : ℝ) : ℂ) • m4Comm A1 A3 + m4Comm (A1 - A3) (A2 + A0))
      + 1  * m4FrobSq (((4 : ℝ) : ℂ) • m4Comm A1 A3 + m4Comm (A1 - A3) (A2 + A0))
      + 24 * m4FrobSq (R0ᴴ * (A1 - A3) * R0)
      + 1  * m4FrobSq (R0ᴴ * (((5 : ℝ) : ℂ) • A2 + A1 + A3 - A0) * R0)
      + 2  * m4FrobSq (R0ᴴ * (((3 : ℝ) : ℂ) • A2 + A1 + A3 - A0) * R0)
      + 24 * m4FrobSq (R1ᴴ * (A2 - A0) * R1)
      + 1  * m4FrobSq (R1ᴴ * (((5 : ℝ) : ℂ) • A3 + A2 + A0 - A1) * R1)
      + 2  * m4FrobSq (R1ᴴ * (((3 : ℝ) : ℂ) • A3 + A2 + A0 - A1) * R1)
      + 24 * m4FrobSq (R2ᴴ * (A3 - A1) * R2)
      + 1  * m4FrobSq (R2ᴴ * (((5 : ℝ) : ℂ) • A0 + A3 + A1 - A2) * R2)
      + 2  * m4FrobSq (R2ᴴ * (((3 : ℝ) : ℂ) • A0 + A3 + A1 - A2) * R2)
      + 24 * m4FrobSq (R3ᴴ * (A0 - A2) * R3)
      + 1  * m4FrobSq (R3ᴴ * (((5 : ℝ) : ℂ) • A1 + A0 + A2 - A3) * R3)
      + 2  * m4FrobSq (R3ᴴ * (((3 : ℝ) : ℂ) • A1 + A0 + A2 - A3) * R3)
      + 4  * m4FrobSq (R0ᴴ * (A0 - A1 - A2 + A3) * R1)
      + 14 * m4FrobSq (R0ᴴ * (A0 - A1) * R1)
      + 18 * m4FrobSq (R0ᴴ * (A2 - A3) * R1)
      + 4  * m4FrobSq (R1ᴴ * (A1 - A2 - A3 + A0) * R2)
      + 14 * m4FrobSq (R1ᴴ * (A1 - A2) * R2)
      + 18 * m4FrobSq (R1ᴴ * (A3 - A0) * R2)
      + 4  * m4FrobSq (R2ᴴ * (A2 - A3 - A0 + A1) * R3)
      + 14 * m4FrobSq (R2ᴴ * (A2 - A3) * R3)
      + 18 * m4FrobSq (R2ᴴ * (A0 - A1) * R3)
      + 4  * m4FrobSq (R3ᴴ * (A3 - A0 - A1 + A2) * R0)
      + 14 * m4FrobSq (R3ᴴ * (A3 - A0) * R0)
      + 18 * m4FrobSq (R3ᴴ * (A1 - A2) * R0)
      + 34 * m4FrobSq (R0ᴴ * (A0 - A2) * R2)
      + 62 * m4FrobSq (R0ᴴ * (A1 + A3) * R2)
      + 34 * m4FrobSq (R1ᴴ * (A1 - A3) * R3)
      + 62 * m4FrobSq (R1ᴴ * (A2 + A0) * R3) := by
  intro A0 A1 A2 A3 S
  have hA0 : A0ᴴ = A0 := by simp [A0, Matrix.conjTranspose_mul]
  have hA1 : A1ᴴ = A1 := by simp [A1, Matrix.conjTranspose_mul]
  have hA2 : A2ᴴ = A2 := by simp [A2, Matrix.conjTranspose_mul]
  have hA3 : A3ᴴ = A3 := by simp [A3, Matrix.conjTranspose_mul]
  have hR0 : R0 * R0ᴴ = A0 := rfl
  have hR1 : R1 * R1ᴴ = A1 := rfl
  have hR2 : R2 * R2ᴴ = A2 := rfl
  have hR3 : R3 * R3ᴴ = A3 := rfl
  rw [m4FrobSq_psd_quad R0 R0 _ (by simp [hA1, hA3]),
      m4FrobSq_psd_quad R0 R0 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R0 R0 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R1 R1 _ (by simp [hA2, hA0]),
      m4FrobSq_psd_quad R1 R1 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R1 R1 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R2 R2 _ (by simp [hA3, hA1]),
      m4FrobSq_psd_quad R2 R2 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R2 R2 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R3 R3 _ (by simp [hA0, hA2]),
      m4FrobSq_psd_quad R3 R3 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R3 R3 _ (by simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R0 R1 _ (by simp [hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R0 R1 _ (by simp [hA0, hA1]),
      m4FrobSq_psd_quad R0 R1 _ (by simp [hA2, hA3]),
      m4FrobSq_psd_quad R1 R2 _ (by simp [hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R1 R2 _ (by simp [hA1, hA2]),
      m4FrobSq_psd_quad R1 R2 _ (by simp [hA3, hA0]),
      m4FrobSq_psd_quad R2 R3 _ (by simp [hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R2 R3 _ (by simp [hA2, hA3]),
      m4FrobSq_psd_quad R2 R3 _ (by simp [hA0, hA1]),
      m4FrobSq_psd_quad R3 R0 _ (by simp [hA0, hA1, hA2, hA3]),
      m4FrobSq_psd_quad R3 R0 _ (by simp [hA3, hA0]),
      m4FrobSq_psd_quad R3 R0 _ (by simp [hA1, hA2]),
      m4FrobSq_psd_quad R0 R2 _ (by simp [hA0, hA2]),
      m4FrobSq_psd_quad R0 R2 _ (by simp [hA1, hA3]),
      m4FrobSq_psd_quad R1 R3 _ (by simp [hA1, hA3]),
      m4FrobSq_psd_quad R1 R3 _ (by simp [hA2, hA0])]
  rw [hR0, hR1, hR2, hR3]
  rw [m4FrobSq_opp_combo 2 A0 A1 A2 A3,
      m4FrobSq_opp_combo 4 A0 A1 A2 A3,
      m4FrobSq_opp_combo 2 A1 A2 A3 A0,
      m4FrobSq_opp_combo 4 A1 A2 A3 A0]
  rw [m4Trace_comm_inner_re A0 A1 A2 A3 hA0 hA2,
      m4Trace_comm_inner_re A1 A2 A3 A0 hA1 hA3]
  rw [m4FrobSq_comm_herm (A0 + A2) (A1 + A3) (by simp [hA0, hA2]) (by simp [hA1, hA3]),
      m4FrobSq_comm_herm A0 A2 hA0 hA2,
      m4FrobSq_comm_herm (A0 - A2) (A1 + A3) (by simp [hA0, hA2]) (by simp [hA1, hA3]),
      m4FrobSq_comm_herm A1 A3 hA1 hA3,
      m4FrobSq_comm_herm (A1 - A3) (A2 + A0) (by simp [hA1, hA3]) (by simp [hA2, hA0])]
  dsimp only [S, m4Multinomial]
  simp only [m4Tr4_add_1, m4Tr4_sub_1,
             m4Tr4_add_2, m4Tr4_sub_2, m4Tr4_smul_2,
             m4Tr4_add_3, m4Tr4_sub_3,
             m4Tr4_add_4, m4Tr4_sub_4, m4Tr4_smul_4]
  have hc_0010 : m4Tr4 A0 A0 A1 A0 = m4Tr4 A0 A0 A0 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0020 : m4Tr4 A0 A0 A2 A0 = m4Tr4 A0 A0 A0 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0021 : m4Tr4 A0 A0 A2 A1 = m4Tr4 A0 A0 A1 A2 := by rw [m4Tr4_rev A0 A0 A2 A1 hA0 hA0 hA2 hA1, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0030 : m4Tr4 A0 A0 A3 A0 = m4Tr4 A0 A0 A0 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0031 : m4Tr4 A0 A0 A3 A1 = m4Tr4 A0 A0 A1 A3 := by rw [m4Tr4_rev A0 A0 A3 A1 hA0 hA0 hA3 hA1, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0032 : m4Tr4 A0 A0 A3 A2 = m4Tr4 A0 A0 A2 A3 := by rw [m4Tr4_rev A0 A0 A3 A2 hA0 hA0 hA3 hA2, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0100 : m4Tr4 A0 A1 A0 A0 = m4Tr4 A0 A0 A0 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_0110 : m4Tr4 A0 A1 A1 A0 = m4Tr4 A0 A0 A1 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0120 : m4Tr4 A0 A1 A2 A0 = m4Tr4 A0 A0 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0130 : m4Tr4 A0 A1 A3 A0 = m4Tr4 A0 A0 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0200 : m4Tr4 A0 A2 A0 A0 = m4Tr4 A0 A0 A0 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_0201 : m4Tr4 A0 A2 A0 A1 = m4Tr4 A0 A1 A0 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_0210 : m4Tr4 A0 A2 A1 A0 = m4Tr4 A0 A0 A1 A2 := by rw [m4Tr4_rev A0 A2 A1 A0 hA0 hA2 hA1 hA0, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0211 : m4Tr4 A0 A2 A1 A1 = m4Tr4 A0 A1 A1 A2 := by rw [m4Tr4_rev A0 A2 A1 A1 hA0 hA2 hA1 hA1, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0220 : m4Tr4 A0 A2 A2 A0 = m4Tr4 A0 A0 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0221 : m4Tr4 A0 A2 A2 A1 = m4Tr4 A0 A1 A2 A2 := by rw [m4Tr4_rev A0 A2 A2 A1 hA0 hA2 hA2 hA1, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0230 : m4Tr4 A0 A2 A3 A0 = m4Tr4 A0 A0 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0231 : m4Tr4 A0 A2 A3 A1 = m4Tr4 A0 A1 A3 A2 := by rw [m4Tr4_rev A0 A2 A3 A1 hA0 hA2 hA3 hA1, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0300 : m4Tr4 A0 A3 A0 A0 = m4Tr4 A0 A0 A0 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_0301 : m4Tr4 A0 A3 A0 A1 = m4Tr4 A0 A1 A0 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_0302 : m4Tr4 A0 A3 A0 A2 = m4Tr4 A0 A2 A0 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_0310 : m4Tr4 A0 A3 A1 A0 = m4Tr4 A0 A0 A1 A3 := by rw [m4Tr4_rev A0 A3 A1 A0 hA0 hA3 hA1 hA0, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0311 : m4Tr4 A0 A3 A1 A1 = m4Tr4 A0 A1 A1 A3 := by rw [m4Tr4_rev A0 A3 A1 A1 hA0 hA3 hA1 hA1, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0312 : m4Tr4 A0 A3 A1 A2 = m4Tr4 A0 A2 A1 A3 := by rw [m4Tr4_rev A0 A3 A1 A2 hA0 hA3 hA1 hA2, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0320 : m4Tr4 A0 A3 A2 A0 = m4Tr4 A0 A0 A2 A3 := by rw [m4Tr4_rev A0 A3 A2 A0 hA0 hA3 hA2 hA0, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0321 : m4Tr4 A0 A3 A2 A1 = m4Tr4 A0 A1 A2 A3 := by rw [m4Tr4_rev A0 A3 A2 A1 hA0 hA3 hA2 hA1, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0322 : m4Tr4 A0 A3 A2 A2 = m4Tr4 A0 A2 A2 A3 := by rw [m4Tr4_rev A0 A3 A2 A2 hA0 hA3 hA2 hA2, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0330 : m4Tr4 A0 A3 A3 A0 = m4Tr4 A0 A0 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0331 : m4Tr4 A0 A3 A3 A1 = m4Tr4 A0 A1 A3 A3 := by rw [m4Tr4_rev A0 A3 A3 A1 hA0 hA3 hA3 hA1, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_0332 : m4Tr4 A0 A3 A3 A2 = m4Tr4 A0 A2 A3 A3 := by rw [m4Tr4_rev A0 A3 A3 A2 hA0 hA3 hA3 hA2, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1000 : m4Tr4 A1 A0 A0 A0 = m4Tr4 A0 A0 A0 A1 := by rw [m4Tr4_cyc]
  have hc_1001 : m4Tr4 A1 A0 A0 A1 = m4Tr4 A0 A0 A1 A1 := by rw [m4Tr4_cyc]
  have hc_1002 : m4Tr4 A1 A0 A0 A2 = m4Tr4 A0 A0 A1 A2 := by rw [m4Tr4_rev A1 A0 A0 A2 hA1 hA0 hA0 hA2, m4Tr4_cyc]
  have hc_1003 : m4Tr4 A1 A0 A0 A3 = m4Tr4 A0 A0 A1 A3 := by rw [m4Tr4_rev A1 A0 A0 A3 hA1 hA0 hA0 hA3, m4Tr4_cyc]
  have hc_1010 : m4Tr4 A1 A0 A1 A0 = m4Tr4 A0 A1 A0 A1 := by rw [m4Tr4_cyc]
  have hc_1011 : m4Tr4 A1 A0 A1 A1 = m4Tr4 A0 A1 A1 A1 := by rw [m4Tr4_cyc]
  have hc_1012 : m4Tr4 A1 A0 A1 A2 = m4Tr4 A0 A1 A2 A1 := by rw [m4Tr4_cyc]
  have hc_1013 : m4Tr4 A1 A0 A1 A3 = m4Tr4 A0 A1 A3 A1 := by rw [m4Tr4_cyc]
  have hc_1020 : m4Tr4 A1 A0 A2 A0 = m4Tr4 A0 A1 A0 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1021 : m4Tr4 A1 A0 A2 A1 = m4Tr4 A0 A1 A1 A2 := by rw [m4Tr4_rev A1 A0 A2 A1 hA1 hA0 hA2 hA1, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1022 : m4Tr4 A1 A0 A2 A2 = m4Tr4 A0 A1 A2 A2 := by rw [m4Tr4_rev A1 A0 A2 A2 hA1 hA0 hA2 hA2, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1023 : m4Tr4 A1 A0 A2 A3 = m4Tr4 A0 A1 A3 A2 := by rw [m4Tr4_rev A1 A0 A2 A3 hA1 hA0 hA2 hA3, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1030 : m4Tr4 A1 A0 A3 A0 = m4Tr4 A0 A1 A0 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1031 : m4Tr4 A1 A0 A3 A1 = m4Tr4 A0 A1 A1 A3 := by rw [m4Tr4_rev A1 A0 A3 A1 hA1 hA0 hA3 hA1, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1032 : m4Tr4 A1 A0 A3 A2 = m4Tr4 A0 A1 A2 A3 := by rw [m4Tr4_rev A1 A0 A3 A2 hA1 hA0 hA3 hA2, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1033 : m4Tr4 A1 A0 A3 A3 = m4Tr4 A0 A1 A3 A3 := by rw [m4Tr4_rev A1 A0 A3 A3 hA1 hA0 hA3 hA3, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1100 : m4Tr4 A1 A1 A0 A0 = m4Tr4 A0 A0 A1 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1101 : m4Tr4 A1 A1 A0 A1 = m4Tr4 A0 A1 A1 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1102 : m4Tr4 A1 A1 A0 A2 = m4Tr4 A0 A1 A1 A2 := by rw [m4Tr4_rev A1 A1 A0 A2 hA1 hA1 hA0 hA2, m4Tr4_cyc]
  have hc_1103 : m4Tr4 A1 A1 A0 A3 = m4Tr4 A0 A1 A1 A3 := by rw [m4Tr4_rev A1 A1 A0 A3 hA1 hA1 hA0 hA3, m4Tr4_cyc]
  have hc_1110 : m4Tr4 A1 A1 A1 A0 = m4Tr4 A0 A1 A1 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1120 : m4Tr4 A1 A1 A2 A0 = m4Tr4 A0 A1 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1121 : m4Tr4 A1 A1 A2 A1 = m4Tr4 A1 A1 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1130 : m4Tr4 A1 A1 A3 A0 = m4Tr4 A0 A1 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1131 : m4Tr4 A1 A1 A3 A1 = m4Tr4 A1 A1 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1132 : m4Tr4 A1 A1 A3 A2 = m4Tr4 A1 A1 A2 A3 := by rw [m4Tr4_rev A1 A1 A3 A2 hA1 hA1 hA3 hA2, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1200 : m4Tr4 A1 A2 A0 A0 = m4Tr4 A0 A0 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1201 : m4Tr4 A1 A2 A0 A1 = m4Tr4 A0 A1 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1202 : m4Tr4 A1 A2 A0 A2 = m4Tr4 A0 A2 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1203 : m4Tr4 A1 A2 A0 A3 = m4Tr4 A0 A2 A1 A3 := by rw [m4Tr4_rev A1 A2 A0 A3 hA1 hA2 hA0 hA3, m4Tr4_cyc]
  have hc_1210 : m4Tr4 A1 A2 A1 A0 = m4Tr4 A0 A1 A2 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1211 : m4Tr4 A1 A2 A1 A1 = m4Tr4 A1 A1 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1220 : m4Tr4 A1 A2 A2 A0 = m4Tr4 A0 A1 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1221 : m4Tr4 A1 A2 A2 A1 = m4Tr4 A1 A1 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1230 : m4Tr4 A1 A2 A3 A0 = m4Tr4 A0 A1 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1231 : m4Tr4 A1 A2 A3 A1 = m4Tr4 A1 A1 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1300 : m4Tr4 A1 A3 A0 A0 = m4Tr4 A0 A0 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1301 : m4Tr4 A1 A3 A0 A1 = m4Tr4 A0 A1 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1302 : m4Tr4 A1 A3 A0 A2 = m4Tr4 A0 A2 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1303 : m4Tr4 A1 A3 A0 A3 = m4Tr4 A0 A3 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1310 : m4Tr4 A1 A3 A1 A0 = m4Tr4 A0 A1 A3 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1311 : m4Tr4 A1 A3 A1 A1 = m4Tr4 A1 A1 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1312 : m4Tr4 A1 A3 A1 A2 = m4Tr4 A1 A2 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_1320 : m4Tr4 A1 A3 A2 A0 = m4Tr4 A0 A1 A3 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1321 : m4Tr4 A1 A3 A2 A1 = m4Tr4 A1 A1 A2 A3 := by rw [m4Tr4_rev A1 A3 A2 A1 hA1 hA3 hA2 hA1, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1322 : m4Tr4 A1 A3 A2 A2 = m4Tr4 A1 A2 A2 A3 := by rw [m4Tr4_rev A1 A3 A2 A2 hA1 hA3 hA2 hA2, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1330 : m4Tr4 A1 A3 A3 A0 = m4Tr4 A0 A1 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1331 : m4Tr4 A1 A3 A3 A1 = m4Tr4 A1 A1 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_1332 : m4Tr4 A1 A3 A3 A2 = m4Tr4 A1 A2 A3 A3 := by rw [m4Tr4_rev A1 A3 A3 A2 hA1 hA3 hA3 hA2, m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2000 : m4Tr4 A2 A0 A0 A0 = m4Tr4 A0 A0 A0 A2 := by rw [m4Tr4_cyc]
  have hc_2001 : m4Tr4 A2 A0 A0 A1 = m4Tr4 A0 A0 A1 A2 := by rw [m4Tr4_cyc]
  have hc_2002 : m4Tr4 A2 A0 A0 A2 = m4Tr4 A0 A0 A2 A2 := by rw [m4Tr4_cyc]
  have hc_2003 : m4Tr4 A2 A0 A0 A3 = m4Tr4 A0 A0 A2 A3 := by rw [m4Tr4_rev A2 A0 A0 A3 hA2 hA0 hA0 hA3, m4Tr4_cyc]
  have hc_2010 : m4Tr4 A2 A0 A1 A0 = m4Tr4 A0 A1 A0 A2 := by rw [m4Tr4_cyc]
  have hc_2011 : m4Tr4 A2 A0 A1 A1 = m4Tr4 A0 A1 A1 A2 := by rw [m4Tr4_cyc]
  have hc_2012 : m4Tr4 A2 A0 A1 A2 = m4Tr4 A0 A1 A2 A2 := by rw [m4Tr4_cyc]
  have hc_2013 : m4Tr4 A2 A0 A1 A3 = m4Tr4 A0 A1 A3 A2 := by rw [m4Tr4_cyc]
  have hc_2020 : m4Tr4 A2 A0 A2 A0 = m4Tr4 A0 A2 A0 A2 := by rw [m4Tr4_cyc]
  have hc_2021 : m4Tr4 A2 A0 A2 A1 = m4Tr4 A0 A2 A1 A2 := by rw [m4Tr4_cyc]
  have hc_2022 : m4Tr4 A2 A0 A2 A2 = m4Tr4 A0 A2 A2 A2 := by rw [m4Tr4_cyc]
  have hc_2023 : m4Tr4 A2 A0 A2 A3 = m4Tr4 A0 A2 A3 A2 := by rw [m4Tr4_cyc]
  have hc_2030 : m4Tr4 A2 A0 A3 A0 = m4Tr4 A0 A2 A0 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2031 : m4Tr4 A2 A0 A3 A1 = m4Tr4 A0 A2 A1 A3 := by rw [m4Tr4_rev A2 A0 A3 A1 hA2 hA0 hA3 hA1, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2032 : m4Tr4 A2 A0 A3 A2 = m4Tr4 A0 A2 A2 A3 := by rw [m4Tr4_rev A2 A0 A3 A2 hA2 hA0 hA3 hA2, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2033 : m4Tr4 A2 A0 A3 A3 = m4Tr4 A0 A2 A3 A3 := by rw [m4Tr4_rev A2 A0 A3 A3 hA2 hA0 hA3 hA3, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2100 : m4Tr4 A2 A1 A0 A0 = m4Tr4 A0 A0 A1 A2 := by rw [m4Tr4_rev A2 A1 A0 A0 hA2 hA1 hA0 hA0]
  have hc_2101 : m4Tr4 A2 A1 A0 A1 = m4Tr4 A0 A1 A2 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2102 : m4Tr4 A2 A1 A0 A2 = m4Tr4 A0 A1 A2 A2 := by rw [m4Tr4_rev A2 A1 A0 A2 hA2 hA1 hA0 hA2, m4Tr4_cyc]
  have hc_2103 : m4Tr4 A2 A1 A0 A3 = m4Tr4 A0 A1 A2 A3 := by rw [m4Tr4_rev A2 A1 A0 A3 hA2 hA1 hA0 hA3, m4Tr4_cyc]
  have hc_2110 : m4Tr4 A2 A1 A1 A0 = m4Tr4 A0 A1 A1 A2 := by rw [m4Tr4_rev A2 A1 A1 A0 hA2 hA1 hA1 hA0]
  have hc_2111 : m4Tr4 A2 A1 A1 A1 = m4Tr4 A1 A1 A1 A2 := by rw [m4Tr4_cyc]
  have hc_2112 : m4Tr4 A2 A1 A1 A2 = m4Tr4 A1 A1 A2 A2 := by rw [m4Tr4_cyc]
  have hc_2113 : m4Tr4 A2 A1 A1 A3 = m4Tr4 A1 A1 A2 A3 := by rw [m4Tr4_rev A2 A1 A1 A3 hA2 hA1 hA1 hA3, m4Tr4_cyc]
  have hc_2120 : m4Tr4 A2 A1 A2 A0 = m4Tr4 A0 A2 A1 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2121 : m4Tr4 A2 A1 A2 A1 = m4Tr4 A1 A2 A1 A2 := by rw [m4Tr4_cyc]
  have hc_2122 : m4Tr4 A2 A1 A2 A2 = m4Tr4 A1 A2 A2 A2 := by rw [m4Tr4_cyc]
  have hc_2123 : m4Tr4 A2 A1 A2 A3 = m4Tr4 A1 A2 A3 A2 := by rw [m4Tr4_cyc]
  have hc_2130 : m4Tr4 A2 A1 A3 A0 = m4Tr4 A0 A2 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2131 : m4Tr4 A2 A1 A3 A1 = m4Tr4 A1 A2 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2132 : m4Tr4 A2 A1 A3 A2 = m4Tr4 A1 A2 A2 A3 := by rw [m4Tr4_rev A2 A1 A3 A2 hA2 hA1 hA3 hA2, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2133 : m4Tr4 A2 A1 A3 A3 = m4Tr4 A1 A2 A3 A3 := by rw [m4Tr4_rev A2 A1 A3 A3 hA2 hA1 hA3 hA3, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2200 : m4Tr4 A2 A2 A0 A0 = m4Tr4 A0 A0 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2201 : m4Tr4 A2 A2 A0 A1 = m4Tr4 A0 A1 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2202 : m4Tr4 A2 A2 A0 A2 = m4Tr4 A0 A2 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2203 : m4Tr4 A2 A2 A0 A3 = m4Tr4 A0 A2 A2 A3 := by rw [m4Tr4_rev A2 A2 A0 A3 hA2 hA2 hA0 hA3, m4Tr4_cyc]
  have hc_2210 : m4Tr4 A2 A2 A1 A0 = m4Tr4 A0 A1 A2 A2 := by rw [m4Tr4_rev A2 A2 A1 A0 hA2 hA2 hA1 hA0]
  have hc_2211 : m4Tr4 A2 A2 A1 A1 = m4Tr4 A1 A1 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2212 : m4Tr4 A2 A2 A1 A2 = m4Tr4 A1 A2 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2213 : m4Tr4 A2 A2 A1 A3 = m4Tr4 A1 A2 A2 A3 := by rw [m4Tr4_rev A2 A2 A1 A3 hA2 hA2 hA1 hA3, m4Tr4_cyc]
  have hc_2220 : m4Tr4 A2 A2 A2 A0 = m4Tr4 A0 A2 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2221 : m4Tr4 A2 A2 A2 A1 = m4Tr4 A1 A2 A2 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2230 : m4Tr4 A2 A2 A3 A0 = m4Tr4 A0 A2 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2231 : m4Tr4 A2 A2 A3 A1 = m4Tr4 A1 A2 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2232 : m4Tr4 A2 A2 A3 A2 = m4Tr4 A2 A2 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2300 : m4Tr4 A2 A3 A0 A0 = m4Tr4 A0 A0 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2301 : m4Tr4 A2 A3 A0 A1 = m4Tr4 A0 A1 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2302 : m4Tr4 A2 A3 A0 A2 = m4Tr4 A0 A2 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2303 : m4Tr4 A2 A3 A0 A3 = m4Tr4 A0 A3 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2310 : m4Tr4 A2 A3 A1 A0 = m4Tr4 A0 A1 A3 A2 := by rw [m4Tr4_rev A2 A3 A1 A0 hA2 hA3 hA1 hA0]
  have hc_2311 : m4Tr4 A2 A3 A1 A1 = m4Tr4 A1 A1 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2312 : m4Tr4 A2 A3 A1 A2 = m4Tr4 A1 A2 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2313 : m4Tr4 A2 A3 A1 A3 = m4Tr4 A1 A3 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2320 : m4Tr4 A2 A3 A2 A0 = m4Tr4 A0 A2 A3 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2321 : m4Tr4 A2 A3 A2 A1 = m4Tr4 A1 A2 A3 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2322 : m4Tr4 A2 A3 A2 A2 = m4Tr4 A2 A2 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_2330 : m4Tr4 A2 A3 A3 A0 = m4Tr4 A0 A2 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2331 : m4Tr4 A2 A3 A3 A1 = m4Tr4 A1 A2 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_2332 : m4Tr4 A2 A3 A3 A2 = m4Tr4 A2 A2 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_3000 : m4Tr4 A3 A0 A0 A0 = m4Tr4 A0 A0 A0 A3 := by rw [m4Tr4_cyc]
  have hc_3001 : m4Tr4 A3 A0 A0 A1 = m4Tr4 A0 A0 A1 A3 := by rw [m4Tr4_cyc]
  have hc_3002 : m4Tr4 A3 A0 A0 A2 = m4Tr4 A0 A0 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3003 : m4Tr4 A3 A0 A0 A3 = m4Tr4 A0 A0 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3010 : m4Tr4 A3 A0 A1 A0 = m4Tr4 A0 A1 A0 A3 := by rw [m4Tr4_cyc]
  have hc_3011 : m4Tr4 A3 A0 A1 A1 = m4Tr4 A0 A1 A1 A3 := by rw [m4Tr4_cyc]
  have hc_3012 : m4Tr4 A3 A0 A1 A2 = m4Tr4 A0 A1 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3013 : m4Tr4 A3 A0 A1 A3 = m4Tr4 A0 A1 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3020 : m4Tr4 A3 A0 A2 A0 = m4Tr4 A0 A2 A0 A3 := by rw [m4Tr4_cyc]
  have hc_3021 : m4Tr4 A3 A0 A2 A1 = m4Tr4 A0 A2 A1 A3 := by rw [m4Tr4_cyc]
  have hc_3022 : m4Tr4 A3 A0 A2 A2 = m4Tr4 A0 A2 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3023 : m4Tr4 A3 A0 A2 A3 = m4Tr4 A0 A2 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3030 : m4Tr4 A3 A0 A3 A0 = m4Tr4 A0 A3 A0 A3 := by rw [m4Tr4_cyc]
  have hc_3031 : m4Tr4 A3 A0 A3 A1 = m4Tr4 A0 A3 A1 A3 := by rw [m4Tr4_cyc]
  have hc_3032 : m4Tr4 A3 A0 A3 A2 = m4Tr4 A0 A3 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3033 : m4Tr4 A3 A0 A3 A3 = m4Tr4 A0 A3 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3100 : m4Tr4 A3 A1 A0 A0 = m4Tr4 A0 A0 A1 A3 := by rw [m4Tr4_rev A3 A1 A0 A0 hA3 hA1 hA0 hA0]
  have hc_3101 : m4Tr4 A3 A1 A0 A1 = m4Tr4 A0 A1 A3 A1 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3102 : m4Tr4 A3 A1 A0 A2 = m4Tr4 A0 A1 A3 A2 := by rw [m4Tr4_rev A3 A1 A0 A2 hA3 hA1 hA0 hA2, m4Tr4_cyc]
  have hc_3103 : m4Tr4 A3 A1 A0 A3 = m4Tr4 A0 A1 A3 A3 := by rw [m4Tr4_rev A3 A1 A0 A3 hA3 hA1 hA0 hA3, m4Tr4_cyc]
  have hc_3110 : m4Tr4 A3 A1 A1 A0 = m4Tr4 A0 A1 A1 A3 := by rw [m4Tr4_rev A3 A1 A1 A0 hA3 hA1 hA1 hA0]
  have hc_3111 : m4Tr4 A3 A1 A1 A1 = m4Tr4 A1 A1 A1 A3 := by rw [m4Tr4_cyc]
  have hc_3112 : m4Tr4 A3 A1 A1 A2 = m4Tr4 A1 A1 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3113 : m4Tr4 A3 A1 A1 A3 = m4Tr4 A1 A1 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3120 : m4Tr4 A3 A1 A2 A0 = m4Tr4 A0 A2 A1 A3 := by rw [m4Tr4_rev A3 A1 A2 A0 hA3 hA1 hA2 hA0]
  have hc_3121 : m4Tr4 A3 A1 A2 A1 = m4Tr4 A1 A2 A1 A3 := by rw [m4Tr4_cyc]
  have hc_3122 : m4Tr4 A3 A1 A2 A2 = m4Tr4 A1 A2 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3123 : m4Tr4 A3 A1 A2 A3 = m4Tr4 A1 A2 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3130 : m4Tr4 A3 A1 A3 A0 = m4Tr4 A0 A3 A1 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_3131 : m4Tr4 A3 A1 A3 A1 = m4Tr4 A1 A3 A1 A3 := by rw [m4Tr4_cyc]
  have hc_3132 : m4Tr4 A3 A1 A3 A2 = m4Tr4 A1 A3 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3133 : m4Tr4 A3 A1 A3 A3 = m4Tr4 A1 A3 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3200 : m4Tr4 A3 A2 A0 A0 = m4Tr4 A0 A0 A2 A3 := by rw [m4Tr4_rev A3 A2 A0 A0 hA3 hA2 hA0 hA0]
  have hc_3201 : m4Tr4 A3 A2 A0 A1 = m4Tr4 A0 A1 A3 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3202 : m4Tr4 A3 A2 A0 A2 = m4Tr4 A0 A2 A3 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3203 : m4Tr4 A3 A2 A0 A3 = m4Tr4 A0 A2 A3 A3 := by rw [m4Tr4_rev A3 A2 A0 A3 hA3 hA2 hA0 hA3, m4Tr4_cyc]
  have hc_3210 : m4Tr4 A3 A2 A1 A0 = m4Tr4 A0 A1 A2 A3 := by rw [m4Tr4_rev A3 A2 A1 A0 hA3 hA2 hA1 hA0]
  have hc_3211 : m4Tr4 A3 A2 A1 A1 = m4Tr4 A1 A1 A2 A3 := by rw [m4Tr4_rev A3 A2 A1 A1 hA3 hA2 hA1 hA1]
  have hc_3212 : m4Tr4 A3 A2 A1 A2 = m4Tr4 A1 A2 A3 A2 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3213 : m4Tr4 A3 A2 A1 A3 = m4Tr4 A1 A2 A3 A3 := by rw [m4Tr4_rev A3 A2 A1 A3 hA3 hA2 hA1 hA3, m4Tr4_cyc]
  have hc_3220 : m4Tr4 A3 A2 A2 A0 = m4Tr4 A0 A2 A2 A3 := by rw [m4Tr4_rev A3 A2 A2 A0 hA3 hA2 hA2 hA0]
  have hc_3221 : m4Tr4 A3 A2 A2 A1 = m4Tr4 A1 A2 A2 A3 := by rw [m4Tr4_rev A3 A2 A2 A1 hA3 hA2 hA2 hA1]
  have hc_3222 : m4Tr4 A3 A2 A2 A2 = m4Tr4 A2 A2 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3223 : m4Tr4 A3 A2 A2 A3 = m4Tr4 A2 A2 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3230 : m4Tr4 A3 A2 A3 A0 = m4Tr4 A0 A3 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_3231 : m4Tr4 A3 A2 A3 A1 = m4Tr4 A1 A3 A2 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_3232 : m4Tr4 A3 A2 A3 A2 = m4Tr4 A2 A3 A2 A3 := by rw [m4Tr4_cyc]
  have hc_3233 : m4Tr4 A3 A2 A3 A3 = m4Tr4 A2 A3 A3 A3 := by rw [m4Tr4_cyc]
  have hc_3300 : m4Tr4 A3 A3 A0 A0 = m4Tr4 A0 A0 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3301 : m4Tr4 A3 A3 A0 A1 = m4Tr4 A0 A1 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3302 : m4Tr4 A3 A3 A0 A2 = m4Tr4 A0 A2 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3303 : m4Tr4 A3 A3 A0 A3 = m4Tr4 A0 A3 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3310 : m4Tr4 A3 A3 A1 A0 = m4Tr4 A0 A1 A3 A3 := by rw [m4Tr4_rev A3 A3 A1 A0 hA3 hA3 hA1 hA0]
  have hc_3311 : m4Tr4 A3 A3 A1 A1 = m4Tr4 A1 A1 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3312 : m4Tr4 A3 A3 A1 A2 = m4Tr4 A1 A2 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3313 : m4Tr4 A3 A3 A1 A3 = m4Tr4 A1 A3 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3320 : m4Tr4 A3 A3 A2 A0 = m4Tr4 A0 A2 A3 A3 := by rw [m4Tr4_rev A3 A3 A2 A0 hA3 hA3 hA2 hA0]
  have hc_3321 : m4Tr4 A3 A3 A2 A1 = m4Tr4 A1 A2 A3 A3 := by rw [m4Tr4_rev A3 A3 A2 A1 hA3 hA3 hA2 hA1]
  have hc_3322 : m4Tr4 A3 A3 A2 A2 = m4Tr4 A2 A2 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3323 : m4Tr4 A3 A3 A2 A3 = m4Tr4 A2 A3 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc]
  have hc_3330 : m4Tr4 A3 A3 A3 A0 = m4Tr4 A0 A3 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_3331 : m4Tr4 A3 A3 A3 A1 = m4Tr4 A1 A3 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  have hc_3332 : m4Tr4 A3 A3 A3 A2 = m4Tr4 A2 A3 A3 A3 := by rw [m4Tr4_cyc, m4Tr4_cyc, m4Tr4_cyc]
  simp only [hc_0010, hc_0020, hc_0021, hc_0030, hc_0031, hc_0032, hc_0100, hc_0110, hc_0120, hc_0130, hc_0200, hc_0201, hc_0210, hc_0211, hc_0220, hc_0221, hc_0230, hc_0231, hc_0300, hc_0301, hc_0302, hc_0310, hc_0311, hc_0312, hc_0320, hc_0321, hc_0322, hc_0330, hc_0331, hc_0332, hc_1000, hc_1001, hc_1002, hc_1003, hc_1010, hc_1011, hc_1012, hc_1013, hc_1020, hc_1021, hc_1022, hc_1023, hc_1030, hc_1031, hc_1032, hc_1033, hc_1100, hc_1101, hc_1102, hc_1103, hc_1110, hc_1120, hc_1121, hc_1130, hc_1131, hc_1132, hc_1200, hc_1201, hc_1202, hc_1203, hc_1210, hc_1211, hc_1220, hc_1221, hc_1230, hc_1231, hc_1300, hc_1301, hc_1302, hc_1303, hc_1310, hc_1311, hc_1312, hc_1320, hc_1321, hc_1322, hc_1330, hc_1331, hc_1332, hc_2000, hc_2001, hc_2002, hc_2003, hc_2010, hc_2011, hc_2012, hc_2013, hc_2020, hc_2021, hc_2022, hc_2023, hc_2030, hc_2031, hc_2032, hc_2033, hc_2100, hc_2101, hc_2102, hc_2103, hc_2110, hc_2111, hc_2112, hc_2113, hc_2120, hc_2121, hc_2122, hc_2123, hc_2130, hc_2131, hc_2132, hc_2133, hc_2200, hc_2201, hc_2202, hc_2203, hc_2210, hc_2211, hc_2212, hc_2213, hc_2220, hc_2221, hc_2230, hc_2231, hc_2232, hc_2300, hc_2301, hc_2302, hc_2303, hc_2310, hc_2311, hc_2312, hc_2313, hc_2320, hc_2321, hc_2322, hc_2330, hc_2331, hc_2332, hc_3000, hc_3001, hc_3002, hc_3003, hc_3010, hc_3011, hc_3012, hc_3013, hc_3020, hc_3021, hc_3022, hc_3023, hc_3030, hc_3031, hc_3032, hc_3033, hc_3100, hc_3101, hc_3102, hc_3103, hc_3110, hc_3111, hc_3112, hc_3113, hc_3120, hc_3121, hc_3122, hc_3123, hc_3130, hc_3131, hc_3132, hc_3133, hc_3200, hc_3201, hc_3202, hc_3203, hc_3210, hc_3211, hc_3212, hc_3213, hc_3220, hc_3221, hc_3222, hc_3223, hc_3230, hc_3231, hc_3232, hc_3233, hc_3300, hc_3301, hc_3302, hc_3303, hc_3310, hc_3311, hc_3312, hc_3313, hc_3320, hc_3321, hc_3322, hc_3323, hc_3330, hc_3331, hc_3332]
  ring

/-- **All-`d` Sharp `13/16` 4-Matrix Quartic Multinomial Inequality :**
For any `d ≥ 1` (`Fintype n`) and any PSD matrices `A_k = R_k R_kᴴ`,
`(13 / 16) * Re tr((A₀ + A₁ + A₂ + A₃)⁴) ≤ M₄(A₀, A₁, A₂, A₃)`. -/
theorem multinomial4_13_16_bound (R0 R1 R2 R3 : Matrix n n ℂ) :
    let A0 := R0 * R0ᴴ
    let A1 := R1 * R1ᴴ
    let A2 := R2 * R2ᴴ
    let A3 := R3 * R3ᴴ
    let S := A0 + A1 + A2 + A3
    ((13 : ℝ) / 16) * m4Tr4 S S S S ≤ m4Multinomial A0 A1 A2 A3 := by
  intro A0 A1 A2 A3 S
  have hid := multinomial4_exact_13_16_integer_identity R0 R1 R2 R3
  have hnn : (0 : ℝ) ≤ 16 * m4Multinomial A0 A1 A2 A3 - 13 * m4Tr4 S S S S := by
    rw [hid]
    have h0 := m4FrobSq_nonneg (m4Comm (A0 + A2) (A1 + A3))
    have h1 := m4FrobSq_nonneg (((2 : ℝ) : ℂ) • m4Comm A0 A2 + m4Comm (A0 - A2) (A1 + A3))
    have h2 := m4FrobSq_nonneg (((4 : ℝ) : ℂ) • m4Comm A0 A2 + m4Comm (A0 - A2) (A1 + A3))
    have h3 := m4FrobSq_nonneg (((2 : ℝ) : ℂ) • m4Comm A1 A3 + m4Comm (A1 - A3) (A2 + A0))
    have h4 := m4FrobSq_nonneg (((4 : ℝ) : ℂ) • m4Comm A1 A3 + m4Comm (A1 - A3) (A2 + A0))
    have h5 := m4FrobSq_nonneg (R0ᴴ * (A1 - A3) * R0)
    have h6 := m4FrobSq_nonneg (R0ᴴ * (((5 : ℝ) : ℂ) • A2 + A1 + A3 - A0) * R0)
    have h7 := m4FrobSq_nonneg (R0ᴴ * (((3 : ℝ) : ℂ) • A2 + A1 + A3 - A0) * R0)
    have h8 := m4FrobSq_nonneg (R1ᴴ * (A2 - A0) * R1)
    have h9 := m4FrobSq_nonneg (R1ᴴ * (((5 : ℝ) : ℂ) • A3 + A2 + A0 - A1) * R1)
    have h10 := m4FrobSq_nonneg (R1ᴴ * (((3 : ℝ) : ℂ) • A3 + A2 + A0 - A1) * R1)
    have h11 := m4FrobSq_nonneg (R2ᴴ * (A3 - A1) * R2)
    have h12 := m4FrobSq_nonneg (R2ᴴ * (((5 : ℝ) : ℂ) • A0 + A3 + A1 - A2) * R2)
    have h13 := m4FrobSq_nonneg (R2ᴴ * (((3 : ℝ) : ℂ) • A0 + A3 + A1 - A2) * R2)
    have h14 := m4FrobSq_nonneg (R3ᴴ * (A0 - A2) * R3)
    have h15 := m4FrobSq_nonneg (R3ᴴ * (((5 : ℝ) : ℂ) • A1 + A0 + A2 - A3) * R3)
    have h16 := m4FrobSq_nonneg (R3ᴴ * (((3 : ℝ) : ℂ) • A1 + A0 + A2 - A3) * R3)
    have h17 := m4FrobSq_nonneg (R0ᴴ * (A0 - A1 - A2 + A3) * R1)
    have h18 := m4FrobSq_nonneg (R0ᴴ * (A0 - A1) * R1)
    have h19 := m4FrobSq_nonneg (R0ᴴ * (A2 - A3) * R1)
    have h20 := m4FrobSq_nonneg (R1ᴴ * (A1 - A2 - A3 + A0) * R2)
    have h21 := m4FrobSq_nonneg (R1ᴴ * (A1 - A2) * R2)
    have h22 := m4FrobSq_nonneg (R1ᴴ * (A3 - A0) * R2)
    have h23 := m4FrobSq_nonneg (R2ᴴ * (A2 - A3 - A0 + A1) * R3)
    have h24 := m4FrobSq_nonneg (R2ᴴ * (A2 - A3) * R3)
    have h25 := m4FrobSq_nonneg (R2ᴴ * (A0 - A1) * R3)
    have h26 := m4FrobSq_nonneg (R3ᴴ * (A3 - A0 - A1 + A2) * R0)
    have h27 := m4FrobSq_nonneg (R3ᴴ * (A3 - A0) * R0)
    have h28 := m4FrobSq_nonneg (R3ᴴ * (A1 - A2) * R0)
    have h29 := m4FrobSq_nonneg (R0ᴴ * (A0 - A2) * R2)
    have h30 := m4FrobSq_nonneg (R0ᴴ * (A1 + A3) * R2)
    have h31 := m4FrobSq_nonneg (R1ᴴ * (A1 - A3) * R3)
    have h32 := m4FrobSq_nonneg (R1ᴴ * (A2 + A0) * R3)
    linarith
  linarith

/-- **Universal Sharpness Witness (`2 × 2` Planar 4-Gon):**
At the rank-1 PSD projections `A_k = R_k R_kᴴ` spaced by `π/4` (`S = 2 I₂`, `tr(S⁴) = 32`),
`M₄(A₀, A₁, A₂, A₃) = 26 = (13 / 16) * 32`, proving `13/16` cannot be improved. -/
theorem multinomial4_planar_4gon_sharpness :
    let R0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let R1 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
    let R2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let R3 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
    let A0 := R0 * R0ᴴ
    let A1 := R1 * R1ᴴ
    let A2 := R2 * R2ᴴ
    let A3 := R3 * R3ᴴ
    let S := A0 + A1 + A2 + A3
    m4Tr4 S S S S = 32 ∧ m4Multinomial A0 A1 A2 A3 = 26 ∧
      m4Multinomial A0 A1 A2 A3 = ((13 : ℝ) / 16) * m4Tr4 S S S S := by
  intro R0 R1 R2 R3 A0 A1 A2 A3 S
  have hA0 : A0 = R0 := by
    ext i j; dsimp only [A0]; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [R0, Fin.sum_univ_two]
  have hA1 : A1 = R1 := by
    ext i j; dsimp only [A1]; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [R1, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hA2 : A2 = R2 := by
    ext i j; dsimp only [A2]; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [R2, Fin.sum_univ_two]
  have hA3 : A3 = R3 := by
    ext i j; dsimp only [A3]; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [R3, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hS : S = !![(2 : ℂ), 0; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, hA0, hA1, hA2, hA3, R0, R1, R2, R3] <;> norm_num
  have htr : m4Tr4 S S S S = 32 := by
    rw [m4Tr4, hS]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have h00 : A0 * A0 = A0 := by rw [hA0]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [R0, Fin.sum_univ_two]
  have h11 : A1 * A1 = A1 := by rw [hA1]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [R1, Fin.sum_univ_two] <;> norm_num
  have h22 : A2 * A2 = A2 := by rw [hA2]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [R2, Fin.sum_univ_two]
  have h33 : A3 * A3 = A3 := by rw [hA3]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [R3, Fin.sum_univ_two] <;> norm_num
  have h02 : A0 * A2 = 0 := by rw [hA0, hA2]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [R0, R2, Fin.sum_univ_two]
  have h13 : A1 * A3 = 0 := by rw [hA1, hA3]; ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [R1, R3, Fin.sum_univ_two]
  have hm4 : m4Multinomial A0 A1 A2 A3 = 26 := by
    unfold m4Multinomial m4Tr4
    simp only [Matrix.mul_assoc, h00, h11, h22, h33, h02, h13, zero_mul, mul_zero,
      Matrix.trace_zero, Complex.zero_re]
    rw [hA0, hA1, hA2, hA3]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, R0, R1, R2, R3]
    norm_num
  exact ⟨htr, hm4, by linarith⟩

/-- Concrete `1 × 1` scalar witness for `multinomial4_13_16_bound`. -/
example :
    let R0 : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let R1 : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let R2 : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let R3 : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    ((13 : ℝ) / 16) * m4Tr4 (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ)
        (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ)
        (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ)
        (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ) ≤
      m4Multinomial (R0 * R0ᴴ) (R1 * R1ᴴ) (R2 * R2ᴴ) (R3 * R3ᴴ) :=
  multinomial4_13_16_bound !![1] !![1] !![1] !![1]

/-- Concrete `2 × 2` planar 4-gon sharpness witness (`13/16` equality). -/
example :
    let R0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let R1 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
    let R2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let R3 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), (1 / 2 : ℂ)]
    m4Multinomial (R0 * R0ᴴ) (R1 * R1ᴴ) (R2 * R2ᴴ) (R3 * R3ᴴ) =
      ((13 : ℝ) / 16) * m4Tr4 (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ)
        (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ)
        (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ)
        (R0 * R0ᴴ + R1 * R1ᴴ + R2 * R2ᴴ + R3 * R3ᴴ) :=
  multinomial4_planar_4gon_sharpness.2.2

end Multinomial4ExactNCSOS

end MatrixInequalities
