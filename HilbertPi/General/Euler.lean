/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.Sequence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Euler's product (paper Lemma `euler`)

Put `u_m = (m + λ) x_m y_m` (`gu`). Then `u_m = λ ∏_{t ≤ m} (1 - λ²/t²)`, so `u` is strictly
decreasing and, by Euler's product for the sine, converges to `sin(πλ)/π`. In particular
`sin(πλ)/π ≤ u_m` for every `m` (`sin_div_pi_le_gu`). For `λ = 1/2` this is Wallis's product.

Bernoulli's inequality gives the decay bound `x_m ≤ (m+1)^{λ-1}` (`gx_le_add_one_rpow`).
-/

namespace HilbertPi.General

open Finset Filter Topology
open scoped Real

/-- `sin (π l) > 0` for `0 < l < 1`. -/
lemma sin_pi_mul_pos (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) : 0 < Real.sin (π * l) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

variable {l : ℝ}

lemma sin_div_pi_pos (h0 : 0 < l) (h1 : l < 1) : 0 < Real.sin (π * l) / π :=
  div_pos (sin_pi_mul_pos l h0 h1) Real.pi_pos

/-! ### Monotonicity of the two sequences -/

/-- `x` is strictly decreasing for `0 < λ < 1`. -/
theorem gx_strictAnti (h0 : 0 < l) (h1 : l < 1) : StrictAnti (gx l) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  rw [gx_succ]
  refine mul_lt_of_lt_one_right (gx_pos l h0 i) ?_
  rw [div_lt_one (by positivity)]
  linarith

/-- `y` is strictly decreasing for `0 < λ < 1`. -/
theorem gy_strictAnti (h0 : 0 < l) (h1 : l < 1) : StrictAnti (gy l) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  rw [gy_succ]
  refine mul_lt_of_lt_one_right (gy_pos l h1 i) ?_
  rw [div_lt_one (by positivity)]
  linarith

/-- `gx λ` is antitone (nonincreasing) for `0 < λ < 1`. -/
lemma gx_antitone (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) : Antitone (gx l) :=
  (gx_strictAnti hl0 hl1).antitone

/-! ### The sequence `u` -/

/-- `u_m = (m + λ) x_m y_m`; for `λ = 1/2` this is the `u` of the warm-up. -/
noncomputable def gu (l : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + l) * gx l m * gy l m

lemma gu_zero (l : ℝ) : gu l 0 = l := by simp [gu, gx_zero, gy_zero]

/-- `u_{m+1} / u_m = 1 - λ² / (m+1)²`. -/
lemma gu_succ (l : ℝ) (m : ℕ) : gu l (m + 1) = gu l m * (1 - l ^ 2 / ((m : ℝ) + 1) ^ 2) := by
  rw [gu, gu, gx_succ, gy_succ]
  push_cast
  field_simp
  ring

lemma gu_pos (h0 : 0 < l) (h1 : l < 1) (m : ℕ) : 0 < gu l m := by
  have hx := gx_pos l h0 m
  have hy := gy_pos l h1 m
  rw [gu]
  positivity

/-- `u_m = λ ∏_{t ≤ m} (1 - λ² / t²)`. -/
lemma gu_eq_prod (l : ℝ) (m : ℕ) :
    gu l m = l * ∏ t ∈ range m, (1 - l ^ 2 / ((t : ℝ) + 1) ^ 2) := by
  induction m with
  | zero => simp [gu_zero]
  | succ m ih => rw [gu_succ, ih, prod_range_succ, mul_assoc]

/-- `u` is strictly decreasing. -/
theorem gu_strictAnti (h0 : 0 < l) (h1 : l < 1) : StrictAnti (gu l) := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  rw [gu_succ]
  refine mul_lt_of_lt_one_right (gu_pos h0 h1 m) ?_
  have : 0 < l ^ 2 / ((m : ℝ) + 1) ^ 2 := by positivity
  linarith

/-- `u_m → sin(πλ)/π`: Euler's product for the sine. -/
theorem tendsto_gu (l : ℝ) : Tendsto (gu l) atTop (𝓝 (Real.sin (π * l) / π)) := by
  refine ((Real.tendsto_euler_sin_prod l).div_const π).congr fun m => ?_
  rw [gu_eq_prod]
  have := Real.pi_pos.ne'
  field_simp

/-- **`sin(πλ)/π ≤ u_m` for every `m`**: a partial product of Euler's product exceeds the
whole product. -/
theorem sin_div_pi_le_gu (h0 : 0 < l) (h1 : l < 1) (m : ℕ) : Real.sin (π * l) / π ≤ gu l m :=
  (gu_strictAnti h0 h1).antitone.le_of_tendsto (tendsto_gu l) m

/-- The tail `∏_{t ≥ n} (1 - λ²/t²)` of Euler's product converges. -/
lemma multipliable_euler_tail (l : ℝ) (n : ℕ) :
    Multipliable fun t : ℕ => 1 - l ^ 2 / ((n : ℝ) + t) ^ 2 := by
  have h : Summable fun t : ℕ => -(l ^ 2 / ((n : ℝ) + t) ^ 2) := by
    have h1 : Summable fun t : ℕ => 1 / (t : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 := ((summable_nat_add_iff n).mpr h1).mul_left (l ^ 2)
    refine (h2.congr fun t => ?_).neg
    push_cast
    rw [mul_one_div, add_comm (t : ℝ)]
  simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable h

/-- `∏_{t ≥ n} (1 - λ²/t²) = (sin(πλ)/π) / u_{n-1}`, with `n = m + 1`. -/
theorem tprod_euler_tail (h0 : 0 < l) (h1 : l < 1) (m : ℕ) :
    ∏' t : ℕ, (1 - l ^ 2 / (((m + 1 : ℕ) : ℝ) + t) ^ 2) = Real.sin (π * l) / π / gu l m := by
  have h2 := (multipliable_euler_tail l (m + 1)).hasProd.tendsto_prod_nat
  have h3 : ∀ N : ℕ, ∏ t ∈ range N, (1 - l ^ 2 / (((m + 1 : ℕ) : ℝ) + t) ^ 2)
      = gu l (N + m) / gu l m := fun N => by
    induction N with
    | zero => rw [prod_range_zero, zero_add, div_self (gu_pos h0 h1 m).ne']
    | succ N ih =>
      rw [prod_range_succ, ih, show N + 1 + m = N + m + 1 by ring, gu_succ]
      push_cast
      rw [show (m : ℝ) + 1 + N = N + m + 1 by ring]
      ring
  simp only [h3] at h2
  exact tendsto_nhds_unique h2
    (((tendsto_add_atTop_iff_nat m).mpr (tendsto_gu l)).div_const (gu l m))

/-- **Euler's product**: `sin(πλ)/π = λ ∏_{t ≥ 1} (1 - λ²/t²)`. -/
theorem sin_div_pi_eq_tprod (h0 : 0 < l) (h1 : l < 1) :
    Real.sin (π * l) / π = l * ∏' t : ℕ, (1 - l ^ 2 / ((t : ℝ) + 1) ^ 2) := by
  have h2 := tprod_euler_tail h0 h1 0
  rw [gu_zero] at h2
  simp only [zero_add, Nat.cast_one, add_comm (1 : ℝ)] at h2
  rw [h2, mul_div_cancel₀ _ h0.ne']

/-- For `λ = 1/2` the factors of Euler's product are the reciprocals of those of Wallis's
product. -/
lemma euler_factor_half {k : ℕ} (hk : 1 ≤ k) : 1 - (1 / 2 : ℝ) ^ 2 / (k : ℝ) ^ 2
    = (2 * (k : ℝ) / (2 * k - 1) * (2 * k / (2 * k + 1)))⁻¹ := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `∏_{t ≥ n} (1 - λ²/t²)⁻¹ = u_{n-1} / (sin(πλ)/π)`, with `n = m + 1`. -/
theorem hasProd_euler_tail_inv (h0 : 0 < l) (h1 : l < 1) (m : ℕ) :
    HasProd (fun t : ℕ => (1 - l ^ 2 / (((m + 1 : ℕ) : ℝ) + t) ^ 2)⁻¹)
      (gu l m / (Real.sin (π * l) / π)) := by
  have h := (multipliable_euler_tail l (m + 1)).hasProd
  rw [tprod_euler_tail h0 h1] at h
  have h2 := (div_pos (sin_div_pi_pos h0 h1) (gu_pos h0 h1 m)).ne'
  rw [← inv_div]
  unfold HasProd at h ⊢
  simpa only [Finset.prod_inv_distrib] using h.inv₀ h2

/-! ### Bernoulli's inequality -/

/-- Bernoulli: `(1 - s)^λ ≤ 1 - λ s` for `s ≤ 1`. -/
lemma one_sub_rpow_le (h0 : 0 < l) (h1 : l < 1) {s : ℝ} (hs : s ≤ 1) :
    (1 - s) ^ l ≤ 1 - l * s := by
  have := rpow_one_add_le_one_add_mul_self (s := -s) (by linarith) h0.le h1.le
  simpa [sub_eq_add_neg] using this

/-- `(m+1)^{1-λ} x_m` is nonincreasing. -/
lemma rpow_mul_gx_succ_le (h0 : 0 < l) (h1 : l < 1) (m : ℕ) :
    ((m : ℝ) + 2) ^ (1 - l) * gx l (m + 1) ≤ ((m : ℝ) + 1) ^ (1 - l) * gx l m := by
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (s := 1 / ((m : ℝ) + 1)) (p := 1 - l)
    (by have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
        linarith) (by linarith) (by linarith)
  have e : (m : ℝ) + 2 = ((m : ℝ) + 1) * (1 + 1 / ((m : ℝ) + 1)) := by
    field_simp
    ring
  have hx := gx_pos l h0 m
  have hP : 0 ≤ ((m : ℝ) + 1) ^ (1 - l) := by positivity
  have hr : 0 ≤ ((m : ℝ) + l) / ((m : ℝ) + 1) := by positivity
  have key : (1 + 1 / ((m : ℝ) + 1)) ^ (1 - l) * (((m : ℝ) + l) / ((m : ℝ) + 1)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hb hr).trans ?_
    rw [← mul_div_assoc, div_le_one hp]
    have h2 : (1 + (1 - l) * (1 / ((m : ℝ) + 1))) * ((m : ℝ) + l)
        = ((m : ℝ) + 1) - (1 - l) ^ 2 / ((m : ℝ) + 1) := by
      field_simp
      ring
    have h3 : 0 ≤ (1 - l) ^ 2 / ((m : ℝ) + 1) := by positivity
    linarith
  rw [gx_succ, e, Real.mul_rpow hp.le (by positivity)]
  calc ((m : ℝ) + 1) ^ (1 - l) * (1 + 1 / ((m : ℝ) + 1)) ^ (1 - l)
        * (gx l m * (((m : ℝ) + l) / ((m : ℝ) + 1)))
      = ((m : ℝ) + 1) ^ (1 - l) * gx l m
        * ((1 + 1 / ((m : ℝ) + 1)) ^ (1 - l) * (((m : ℝ) + l) / ((m : ℝ) + 1))) := by ring
    _ ≤ ((m : ℝ) + 1) ^ (1 - l) * gx l m * 1 :=
        mul_le_mul_of_nonneg_left key (mul_nonneg hP hx.le)
    _ = _ := mul_one _

/-- **Decay of `x`**: `x_m ≤ (m+1)^{λ-1}`. -/
theorem gx_le_add_one_rpow (h0 : 0 < l) (h1 : l < 1) (m : ℕ) :
    gx l m ≤ ((m : ℝ) + 1) ^ (l - 1) := by
  have h : ((m : ℝ) + 1) ^ (1 - l) * gx l m ≤ 1 := by
    induction m with
    | zero => simp [gx_zero]
    | succ m ih =>
      refine le_trans ?_ ih
      have := rpow_mul_gx_succ_le h0 h1 m
      push_cast
      rwa [show (m : ℝ) + 1 + 1 = m + 2 by ring]
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [show l - 1 = -(1 - l) by ring, Real.rpow_neg hp.le, ← one_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  linarith

/-- `x_m → 0`. -/
lemma tendsto_gx (h0 : 0 < l) (h1 : l < 1) : Tendsto (gx l) atTop (𝓝 0) := by
  refine squeeze_zero (fun m => (gx_pos l h0 m).le) (gx_le_add_one_rpow h0 h1) ?_
  have h := (tendsto_rpow_neg_atTop (show 0 < 1 - l by linarith)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine h.congr fun m => ?_
  simp

end HilbertPi.General
