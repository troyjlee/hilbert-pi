/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.EigenMatrix

/-!
# Entrywise domination: `T ≤ π • M` (paper Theorem `dom-half`)

`T n` is the half-Hilbert matrix, with entries `1/(i+j+1/2)` above the
anti-diagonal (`i + j < n`) and `0` below. We prove `T n i j ≤ π * M n i j`
entrywise, and deduce the row bound `∑ j < n, T n i j * x j ≤ π * x i`.

Since `x` is decreasing, the closed form gives `M n i j ≥ u (n-1) / (i+j+1/2)`, and
`1/π ≤ u (n-1)` by Wallis's product (`one_div_pi_le_u`).
-/

namespace HilbertPi

open Real Finset

/-- The half-Hilbert matrix (paper Corollary `half-norm`, with parameter `λ = 1/2`). -/
noncomputable def T (n i j : ℕ) : ℝ :=
  if i + j < n then 1 / ((i : ℝ) + (j : ℝ) + 1 / 2) else 0

lemma T_nonneg (n i j : ℕ) : 0 ≤ T n i j := by
  unfold T
  split
  · positivity
  · exact le_rfl

lemma T_symm (n i j : ℕ) : T n i j = T n j i := by
  unfold T
  rw [add_comm i j, add_comm (i : ℝ) (j : ℝ)]

/-- The sequence `x` is nonincreasing. -/
lemma x_antitone : Antitone x :=
  antitone_nat_of_succ_le fun m => by
    have h := x_sub_x_succ m
    have hx : 0 ≤ x m / (2 * (m : ℝ) + 2) := div_nonneg (x_nonneg m) (by positivity)
    linarith

/-- **Domination, for each `n`**: `u (n-1) / (k+1/2) ≤ M n i j` for `k = i + j < n`, since `x` is
nonincreasing. -/
lemma u_div_le_M {n i j : ℕ} (h : i + j < n) :
    u (n - 1) / ((i : ℝ) + (j : ℝ) + 1 / 2) ≤ M n i j := by
  have hx := x_nonneg (n - 1)
  have hle : x (n - 1) ≤ x (n - 1 - (i + j)) := x_antitone (Nat.sub_le _ _)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hd : (0 : ℝ) < (i : ℝ) + (j : ℝ) + 1 / 2 := by positivity
  rw [M_closed h, div_le_iff₀ hd, u, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h2 : (0 : ℝ) ≤ (n : ℝ) - 1 + 1 / 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hx) h2
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · ring
  · field_simp
    ring

/-- **Entrywise domination** (paper Theorem `dom-half`): `T n i j ≤ π * M n i j`. -/
lemma T_le_pi_mul_M (n i j : ℕ) : T n i j ≤ π * M n i j := by
  rcases lt_or_ge (i + j) n with h | h
  · have hp := Real.pi_pos
    have hu : 1 ≤ π * u (n - 1) := by
      have := (div_le_iff₀ hp).mp (one_div_pi_le_u (n - 1))
      linarith
    rw [T, if_pos h]
    calc 1 / ((i : ℝ) + (j : ℝ) + 1 / 2)
        ≤ π * u (n - 1) / ((i : ℝ) + (j : ℝ) + 1 / 2) := by gcongr
      _ = π * (u (n - 1) / ((i : ℝ) + (j : ℝ) + 1 / 2)) := by ring
      _ ≤ π * M n i j := mul_le_mul_of_nonneg_left (u_div_le_M h) hp.le
  · -- below the anti-diagonal: both sides are zero
    have hT : T n i j = 0 := by
      unfold T
      rw [if_neg (by omega)]
    rw [hT, M_eq_zero h, mul_zero]

/-- **Row bound**: `∑ j < n, T n i j * x j ≤ π * x i`, for every `i`
(rows `i ≥ n` are identically zero). This is the input to the Schur test. -/
lemma T_row_bound (n i : ℕ) : ∑ j ∈ range n, T n i j * x j ≤ π * x i := by
  rcases lt_or_ge i n with hi | hi
  · calc ∑ j ∈ range n, T n i j * x j
        ≤ ∑ j ∈ range n, π * M n i j * x j := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (T_le_pi_mul_M n i j) (x_nonneg j)
      _ = π * ∑ j ∈ range n, M n i j * x j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = π * x i := by rw [eig n i hi]
  · have hz : ∀ j ∈ range n, T n i j * x j = 0 := by
      intro j hj
      have : ¬ i + j < n := by omega
      unfold T
      rw [if_neg this, zero_mul]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
    have := x_pos i
    positivity

end HilbertPi
