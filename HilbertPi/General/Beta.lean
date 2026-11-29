/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.Sequence
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Probability.Distributions.Beta

/-!
# Generating functions and a Beta integral (paper Sections 4 and 5)

The sequences `gx`, `gy` are the binomial coefficients `(-1)^i C(-λ, i)` and
`(-1)^i C(λ-1, i)`, with generating functions `(1-z)^{-λ}` and `(1-z)^{λ-1}`.
Integrating the first against `t^{a-1} (1-t)^{b-1}` over `(0, 1)` term by term gives

  `∑ j, gx λ j * B(j + a, b) = B(a, b - λ)`     (`hasSum_gx_mul_beta`),

where `B(a, b) = Γ(a) Γ(b) / Γ(a + b)`. Two special cases are the statements of the
paper's remarks in Section 5:

* `hasSum_gx_div` — `∑ j, x_j / (i + j + λ) = π csc(πλ) x_i` for every `0 < λ < 1`;
* `hasSum_gx_sq` — `∑ j, x_j² = Γ(1 - 2λ) / Γ(1 - λ)²` for `0 < λ < 1/2`.
-/

namespace HilbertPi.General

open Finset MeasureTheory ProbabilityTheory
open scoped Real ENNReal

/-! ### Binomial coefficients and generating functions -/

lemma smeval_descPochhammer (r : ℝ) (i : ℕ) :
    (descPochhammer ℤ i).smeval r = ∏ t ∈ range i, (r - t) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

lemma factorial_mul_choose (r : ℝ) (i : ℕ) :
    (i.factorial : ℝ) * Ring.choose r i = ∏ t ∈ range i, (r - t) := by
  rw [← smeval_descPochhammer, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- `x_i = (-1)^i C(-λ, i)` (paper Section 4). -/
theorem gx_eq_choose (l : ℝ) (i : ℕ) : gx l i = (-1) ^ i * Ring.choose (-l) i := by
  have hf : (i.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [mul_left_comm, factorial_mul_choose, gx, prod_div_distrib,
    ← prod_range_add_one_eq_factorial]
  push_cast
  rw [mul_div_cancel₀]
  · have h : (-1 : ℝ) ^ i = ∏ _t ∈ range i, (-1 : ℝ) := by simp
    rw [h, ← prod_mul_distrib]
    exact prod_congr rfl fun t _ => by ring
  · exact prod_ne_zero_iff.mpr fun t _ => by positivity

/-- Replacing `λ` by `1 - λ` exchanges the two sequences. -/
lemma gx_one_sub (l : ℝ) (i : ℕ) : gx (1 - l) i = gy l i := by
  rw [gx, gy]
  exact prod_congr rfl fun t _ => by ring

/-- `y_i = (-1)^i C(λ-1, i)` (paper Section 4). -/
theorem gy_eq_choose (l : ℝ) (i : ℕ) : gy l i = (-1) ^ i * Ring.choose (l - 1) i := by
  rw [← gx_one_sub, gx_eq_choose, neg_sub]

/-- The generating function `∑ x_i z^i = (1 - z)^{-λ}` (paper Section 4). -/
theorem hasSum_gx_mul_pow (l : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun j => gx l j * t ^ j) ((1 - t) ^ (-l)) := by
  have ht' : ‖t‖ₑ < 1 := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr ht
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -l)).hasSum (y := -t)
    (by simpa using ht')
  rw [show (1 : ℝ) + (0 + -t) = 1 - t by ring] at h
  refine HasSum.congr_fun h fun j => ?_
  rw [gx_eq_choose, binomialSeries_apply]
  simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_pow t]
  ring

/-- The generating function `∑ y_i z^i = (1 - z)^{λ-1}` (paper Section 4). -/
theorem hasSum_gy_mul_pow (l : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun j => gy l j * t ^ j) ((1 - t) ^ (l - 1)) := by
  have h := hasSum_gx_mul_pow (1 - l) ht
  simpa only [gx_one_sub, neg_sub] using h

/-! ### The Beta integral -/

lemma lintegral_rpow_mul_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1))
      = ENNReal.ofReal (beta a b) := by
  have hB := beta_pos ha hb
  have h1 := lintegral_betaPDF_eq_one ha hb
  rw [lintegral_betaPDF] at h1
  have h2 : ∀ t : ℝ, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1))
      = ENNReal.ofReal (beta a b) * ENNReal.ofReal (1 / beta a b * t ^ (a - 1) * (1 - t) ^ (b - 1))
      := fun t => by
    rw [← ENNReal.ofReal_mul hB.le]
    congr 1
    field_simp
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]

/-- **The Beta sum**: `∑ j, x_j B(j + a, b) = B(a, b - λ)` for `a > 0` and `b > λ > 0`,
where `B(a, b) = Γ(a) Γ(b) / Γ(a + b)`. -/
theorem hasSum_gx_mul_beta {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : l < b) :
    HasSum (fun j : ℕ => gx l j * beta (j + a) b) (beta a (b - l)) := by
  have hb0 : 0 < b := hl.trans hb
  have hnn : ∀ j : ℕ, 0 ≤ gx l j * beta (j + a) b := fun j =>
    mul_nonneg (gx_pos l hl j).le (beta_pos (by positivity) hb0).le
  -- the sum in `ℝ≥0∞`, by Tonelli
  have key : ∑' j : ℕ, ENNReal.ofReal (gx l j * beta (j + a) b)
      = ENNReal.ofReal (beta a (b - l)) := by
    have h1 : ∀ j : ℕ, ENNReal.ofReal (gx l j * beta (j + a) b)
        = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (gx l j) * ENNReal.ofReal (t ^ ((j : ℝ) + a - 1) * (1 - t) ^ (b - 1)) :=
      fun j => by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_rpow_mul_rpow (by positivity) hb0, ENNReal.ofReal_mul (gx_pos l hl j).le]
    simp only [h1]
    rw [← lintegral_tsum fun j => by fun_prop, ← lintegral_rpow_mul_rpow ha (sub_pos.mpr hb)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h2 : ∀ j : ℕ, ENNReal.ofReal (gx l j)
        * ENNReal.ofReal (t ^ ((j : ℝ) + a - 1) * (1 - t) ^ (b - 1))
        = ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1) * (gx l j * t ^ j)) := fun j => by
      rw [← ENNReal.ofReal_mul (gx_pos l hl j).le,
        show (j : ℝ) + a - 1 = (a - 1) + (j : ℝ) by ring, Real.rpow_add ht0, Real.rpow_natCast]
      congr 1
      ring
    have hs := (hasSum_gx_mul_pow l (abs_lt.mpr ⟨by linarith, ht.2⟩)).mul_left
      (t ^ (a - 1) * (1 - t) ^ (b - 1))
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => ?_) hs.summable, hs.tsum_eq]
    · rw [mul_assoc, ← Real.rpow_add ht1]
      congr 3
      ring
    · have := (gx_pos l hl j).le
      positivity
  have hsum : Summable fun j : ℕ => gx l j * beta (j + a) b := by
    have h := ENNReal.summable_toReal (key ▸ ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) (beta_pos ha (sub_pos.mpr hb)).le] at key
  exact key ▸ hsum.hasSum

/-- **The formal eigenvector** (paper Section 5, last remark): for every `0 < λ < 1`,
`∑ j, x_j / (i + j + λ) = π csc(πλ) x_i`. -/
theorem hasSum_gx_div {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (i : ℕ) :
    HasSum (fun j : ℕ => gx l j / ((i : ℝ) + (j : ℝ) + l))
      (π / Real.sin (π * l) * gx l i) := by
  have hi : 0 < (i : ℝ) + l := by positivity
  have h := hasSum_gx_mul_beta h0 hi h1
  have hval : beta ((i : ℝ) + l) (1 - l) = π / Real.sin (π * l) * gx l i := by
    rw [beta, gx_eq_Gamma l h0, ← Real.Gamma_mul_Gamma_one_sub,
      show (i : ℝ) + l + (1 - l) = i + 1 by ring]
    have := (Real.Gamma_pos_of_pos h0).ne'
    field_simp
  rw [hval] at h
  refine HasSum.congr_fun h fun j => ?_
  have hj : 0 < (j : ℝ) + ((i : ℝ) + l) := by positivity
  rw [beta, Real.Gamma_one, Real.Gamma_add_one hj.ne', mul_one]
  have := (Real.Gamma_pos_of_pos hj).ne'
  rw [div_mul_cancel_right₀ this, div_eq_mul_inv]
  congr 2
  ring

/-- **The norm of the eigenvector** (paper Section 5, first remark; Gauss): for
`0 < λ < 1/2`, `∑ j, x_j² = Γ(1 - 2λ) / Γ(1 - λ)²`. -/
theorem hasSum_gx_sq {l : ℝ} (h0 : 0 < l) (h1 : l < 1 / 2) :
    HasSum (fun j : ℕ => gx l j ^ 2) (Real.Gamma (1 - 2 * l) / Real.Gamma (1 - l) ^ 2) := by
  have hl := (Real.Gamma_pos_of_pos h0).ne'
  have hl' := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - l)).ne'
  have h := (hasSum_gx_mul_beta (l := l) (a := l) (b := 1 - l) h0 h0 (by linarith)).div_const
    (Real.Gamma l * Real.Gamma (1 - l))
  have hval : beta l (1 - l - l) / (Real.Gamma l * Real.Gamma (1 - l))
      = Real.Gamma (1 - 2 * l) / Real.Gamma (1 - l) ^ 2 := by
    rw [beta, show l + (1 - l - l) = 1 - l by ring, show 1 - l - l = 1 - 2 * l by ring]
    field_simp
  rw [hval] at h
  refine HasSum.congr_fun h fun j => ?_
  rw [beta, show (j : ℝ) + l + (1 - l) = j + 1 by ring, gx_eq_Gamma l h0]
  field_simp

end HilbertPi.General
