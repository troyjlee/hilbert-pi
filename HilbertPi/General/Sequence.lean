/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The two sequences for general `λ` (paper Section 4)

For `0 < l < 1` we define
`gx i = ∏_{t<i} (t+l)/(t+1)` and `gy i = ∏_{t<i} (t+1-l)/(t+1)`,
and prove their ratio identities and positivity. Their expressions by the
Γ function are in `Gamma.lean`, and their binomial forms in `Beta.lean`.
-/

namespace HilbertPi.General

open Real Finset

variable (l : ℝ)

/-- The eigenvector sequence `gx i = ∏_{t<i} (t+l)/(t+1)`. -/
noncomputable def gx (i : ℕ) : ℝ := ∏ t ∈ range i, ((t : ℝ) + l) / ((t : ℝ) + 1)

/-- The dual sequence `gy i = ∏_{t<i} (t+1-l)/(t+1)`. -/
noncomputable def gy (i : ℕ) : ℝ := ∏ t ∈ range i, ((t : ℝ) + 1 - l) / ((t : ℝ) + 1)

lemma gx_zero : gx l 0 = 1 := by simp [gx]
lemma gy_zero : gy l 0 = 1 := by simp [gy]

/-- Ratio identity for `gx` (paper eq. `ratio-gen`). -/
lemma gx_succ (i : ℕ) : gx l (i + 1) = gx l i * (((i : ℝ) + l) / ((i : ℝ) + 1)) := by
  rw [gx, gx, Finset.prod_range_succ]

/-- Ratio identity for `gy` (paper eq. `ratio-gen`). -/
lemma gy_succ (i : ℕ) : gy l (i + 1) = gy l i * (((i : ℝ) + 1 - l) / ((i : ℝ) + 1)) := by
  rw [gy, gy, Finset.prod_range_succ]

lemma gx_pos (hl0 : 0 < l) (i : ℕ) : 0 < gx l i := by
  apply Finset.prod_pos
  intro t _
  have : (0 : ℝ) < (t : ℝ) + l := by positivity
  positivity

lemma gy_pos (hl1 : l < 1) (i : ℕ) : 0 < gy l i := by
  apply Finset.prod_pos
  intro t _
  have h1 : (0 : ℝ) < (t : ℝ) + 1 - l := by
    have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith
  positivity

/-- `(i+1) * gx (i+1) = (i+l) * gx i` — division-free ratio. -/
lemma succ_mul_gx_succ (i : ℕ) :
    ((i : ℝ) + 1) * gx l (i + 1) = ((i : ℝ) + l) * gx l i := by
  rw [gx_succ]
  have : ((i : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- `(i+1) * gy (i+1) = (i+1-l) * gy i` — division-free ratio. -/
lemma succ_mul_gy_succ (i : ℕ) :
    ((i : ℝ) + 1) * gy l (i + 1) = ((i : ℝ) + 1 - l) * gy l i := by
  rw [gy_succ]
  have : ((i : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- `gx i - gx (i+1) = (1-l)/(i+1) * gx i`, used in the closed form. -/
lemma gx_sub_gx_succ (i : ℕ) :
    gx l i - gx l (i + 1) = (1 - l) / ((i : ℝ) + 1) * gx l i := by
  rw [gx_succ]
  have : ((i : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

end HilbertPi.General
