/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.EigenMatrix
import HilbertPi.General.Euler

/-!
# Entrywise domination for general `λ` (paper Theorem `dom-gen`)

`T l n` is the half-Hilbert matrix with parameter `λ = l`: entries
`1/(i+j+l)` above the anti-diagonal, `0` below. Since `y` is decreasing, the closed form
gives `M l n i j ≥ u_{n-1} / (i+j+l)`, and `u_{n-1} ≥ sin(πl)/π` because a partial product of
Euler's product exceeds the whole product. Hence `T l n i j ≤ (π / sin(π l)) * M l n i j`
entrywise, and `∑_j T l n i j * gx j ≤ (π / sin(π l)) * gx i`.
-/

namespace HilbertPi.General

open Real Finset

variable (l : ℝ)

/-- The half-Hilbert matrix with parameter `l` (paper Theorem `main`). -/
noncomputable def T (n i j : ℕ) : ℝ :=
  if i + j < n then 1 / (((i : ℝ) + (j : ℝ)) + l) else 0

lemma T_nonneg (hl0 : 0 < l) (n i j : ℕ) : 0 ≤ T l n i j := by
  unfold T
  split
  · positivity
  · exact le_rfl

lemma T_symm (n i j : ℕ) : T l n i j = T l n j i := by
  unfold T
  rw [add_comm i j, add_comm (i : ℝ) (j : ℝ)]

/-- `M_n[i,j] = u_{n-1} / (k+l) * (y_{n-1-k} / y_{n-1})` for `k = i + j < n`. -/
lemma M_eq_gu (hl0 : 0 < l) (hl1 : l < 1) {n i j : ℕ} (h : i + j < n) :
    M l n i j = gu l (n - 1) / (((i + j : ℕ) : ℝ) + l)
      * (gy l (n - 1 - (i + j)) / gy l (n - 1)) := by
  rw [M_closed l hl0 hl1 h, gu, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hy := (gy_pos l hl1 (n - 1)).ne'
  have hk : ((i + j : ℕ) : ℝ) + l ≠ 0 := by positivity
  field_simp

/-- **Domination, for each `n`**: `u_{n-1} / (k+l) ≤ M_n[i,j]` for `k = i + j < n`, since `y`
is decreasing. -/
lemma gu_div_le_M (hl0 : 0 < l) (hl1 : l < 1) {n i j : ℕ} (h : i + j < n) :
    gu l (n - 1) / (((i + j : ℕ) : ℝ) + l) ≤ M l n i j := by
  rw [M_eq_gu l hl0 hl1 h]
  have hu := gu_pos hl0 hl1 (n - 1)
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [one_le_div (gy_pos l hl1 _)]
  exact (gy_strictAnti hl0 hl1).antitone (Nat.sub_le _ _)

/-- **Entrywise domination** (paper Theorem `dom-gen`):
`(sin(πl)/π) / (k+l) ≤ M_n[i,j]` for `k = i + j < n`. -/
lemma sin_div_pi_div_le_M (hl0 : 0 < l) (hl1 : l < 1) {n i j : ℕ} (h : i + j < n) :
    Real.sin (π * l) / π / (((i + j : ℕ) : ℝ) + l) ≤ M l n i j :=
  (div_le_div_of_nonneg_right (sin_div_pi_le_gu hl0 hl1 (n - 1)) (by positivity)).trans
    (gu_div_le_M l hl0 hl1 h)

/-- **Entrywise domination**: `T l n i j ≤ (π/sin(πl)) * M l n i j`. -/
lemma T_le (hl0 : 0 < l) (hl1 : l < 1) (n i j : ℕ) :
    T l n i j ≤ (π / Real.sin (π * l)) * M l n i j := by
  rcases lt_or_ge (i + j) n with h | h
  · have hs := sin_pi_mul_pos l hl0 hl1
    have hp := Real.pi_pos
    have hk : 0 < ((i + j : ℕ) : ℝ) + l := by positivity
    calc T l n i j = π / Real.sin (π * l)
          * (Real.sin (π * l) / π / (((i + j : ℕ) : ℝ) + l)) := by
          rw [T, if_pos h, ← Nat.cast_add, div_div, div_mul_div_comm, mul_comm π,
            mul_div_mul_left _ _ hs.ne', ← div_div, div_self hp.ne']
      _ ≤ π / Real.sin (π * l) * M l n i j :=
          mul_le_mul_of_nonneg_left (sin_div_pi_div_le_M l hl0 hl1 h) (by positivity)
  · rw [show T l n i j = 0 by rw [T, if_neg (by omega)], M_eq_zero l h, mul_zero]

/-- **Row bound**: `∑_j T l n i j * gx j ≤ (π/sin(πl)) * gx i` for every `i`. -/
lemma T_row_bound (hl0 : 0 < l) (hl1 : l < 1) (n i : ℕ) :
    ∑ j ∈ range n, T l n i j * gx l j ≤ (π / Real.sin (π * l)) * gx l i := by
  have hθ : 0 < π / Real.sin (π * l) := by
    have := sin_pi_mul_pos l hl0 hl1
    positivity
  rcases lt_or_ge i n with hi | hi
  · calc ∑ j ∈ range n, T l n i j * gx l j
        ≤ ∑ j ∈ range n, (π / Real.sin (π * l)) * M l n i j * gx l j := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (T_le l hl0 hl1 n i j) (gx_pos l hl0 j).le
      _ = (π / Real.sin (π * l)) * ∑ j ∈ range n, M l n i j * gx l j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = (π / Real.sin (π * l)) * gx l i := by rw [eig l n i hi]
  · have hz : ∀ j ∈ range n, T l n i j * gx l j = 0 := by
      intro j _
      rw [show T l n i j = 0 by rw [T, if_neg (by omega)], zero_mul]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
    have := gx_pos l hl0 i
    positivity

end HilbertPi.General
