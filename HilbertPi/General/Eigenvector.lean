/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.Sequence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# The eigenvector identity (paper Proposition `exact-eig`)

For every `0 < λ < 1`,

  `∑ j, x_j / (i + j + λ) = π csc(πλ) x_i`     (`hasSum_gx_div`).

The proof follows the paper. Put `F(a) = ∑ j, x_j / (j + a)` (`rowSum`).

* The difference `(a + 1 - λ) F(a+1) - a F(a)` telescopes to `0` (`rowSum_add_one`).
* At `a = i + λ` this is the recurrence of `x`, so `F(i + λ) = F(λ) x_i` (`rowSum_add_self`).
* At the integers it gives `F(N) = 1 / (N y_N)` (`mul_gy_mul_rowSum`).
* `F` is decreasing, so `F(N+1) ≤ F(N+λ) ≤ F(N)`, which gives `F(λ) = 1 / lim N x_N y_N`.
* Euler's product for the sine gives `N x_N y_N → sin(πλ)/π` (`tendsto_mul_gx_mul_gy`).

Euler's product, `Real.tendsto_euler_sin_prod`, is the only analytic input beyond the
divergence of the harmonic series: there are no integrals and no Gamma function.
-/

namespace HilbertPi.General

open Finset Filter Topology
open scoped Real

/-- `gx λ` is antitone (nonincreasing) for `0 < λ < 1`. -/
lemma gx_antitone (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) : Antitone (gx l) := by
  refine antitone_nat_of_succ_le fun m => ?_
  rw [gx_succ]
  refine mul_le_of_le_one_right (gx_pos l hl0 m).le ?_
  rw [div_le_one (by positivity)]
  linarith

variable {l : ℝ}

/-! ### Convergence -/

/-- `(1 - λ) ∑_{j<N} x_j / (j + 1) = 1 - x_N`. -/
lemma sum_gx_div_add_one (N : ℕ) :
    (1 - l) * ∑ j ∈ range N, gx l j / ((j : ℝ) + 1) = 1 - gx l N := by
  have h := sum_range_sub' (gx l) N
  rw [gx_zero] at h
  rw [mul_sum, ← h]
  refine sum_congr rfl fun j _ => ?_
  rw [gx_sub_gx_succ]
  ring

lemma summable_gx_div_add_one (h0 : 0 < l) (h1 : l < 1) :
    Summable fun j : ℕ => gx l j / ((j : ℝ) + 1) := by
  refine summable_of_sum_range_le (c := 1 / (1 - l))
    (fun j => div_nonneg (gx_pos l h0 j).le (by positivity)) fun N => ?_
  rw [le_div_iff₀ (by linarith), mul_comm, sum_gx_div_add_one]
  linarith [gx_pos l h0 N]

/-- `x_j → 0`, because `∑ x_j / (j + 1)` converges and the harmonic series does not. -/
lemma tendsto_gx (h0 : 0 < l) (h1 : l < 1) : Tendsto (gx l) atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range (gx l)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (gx_pos l h0 j).le⟩
  have ht := tendsto_atTop_ciInf (gx_antitone l h0 h1) hbdd
  set ξ := ⨅ j, gx l j
  have hξ : 0 ≤ ξ := le_ciInf fun j => (gx_pos l h0 j).le
  rcases hξ.eq_or_lt with h | h
  · rwa [← h] at ht
  · exfalso
    have hs : Summable fun j : ℕ => ξ * (1 / ((j : ℝ) + 1)) :=
      (summable_gx_div_add_one h0 h1).of_nonneg_of_le (fun j => by positivity) fun j => by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (ciInf_le hbdd j) (by positivity)
    have hs' : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) := (summable_mul_left_iff h.ne').mp hs
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp ?_)
    simpa using hs'

/-! ### The row sums -/

/-- `F(a) = ∑ j, x_j / (j + a)`. The `i`-th entry of `H_λ x` is `F(i + λ)`. -/
noncomputable def rowSum (l a : ℝ) : ℝ := ∑' j : ℕ, gx l j / ((j : ℝ) + a)

lemma summable_gx_div_add (h0 : 0 < l) (h1 : l < 1) {a : ℝ} (ha : 0 < a) :
    Summable fun j : ℕ => gx l j / ((j : ℝ) + a) := by
  refine ((summable_gx_div_add_one h0 h1).mul_left (1 + 1 / a)).of_nonneg_of_le
    (fun j => div_nonneg (gx_pos l h0 j).le (by positivity)) fun j => ?_
  have hx := gx_pos l h0 j
  have hj : (0 : ℝ) ≤ (j : ℝ) / a := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h2 : (1 + 1 / a) * (gx l j / ((j : ℝ) + 1)) * ((j : ℝ) + a)
      = gx l j * ((1 + 1 / a) * ((j : ℝ) + a) / ((j : ℝ) + 1)) := by ring
  have h3 : (1 + 1 / a) * ((j : ℝ) + a) = j + 1 + (j / a + a) := by
    field_simp
    ring
  rw [h2]
  refine le_mul_of_one_le_right hx.le ?_
  rw [one_le_div (by positivity), h3]
  linarith

lemma rowSum_anti (h0 : 0 < l) (h1 : l < 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rowSum l b ≤ rowSum l a := by
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_gx_div_add h0 h1 (ha.trans_le hab))
    (summable_gx_div_add h0 h1 ha)
  exact div_le_div_of_nonneg_left (gx_pos l h0 j).le (by positivity) (by linarith)

/-- The telescoping identity: with `c_j = j x_j / (j + a)`, the right side is
`c_j - c_{j+1}`. -/
lemma gx_div_telescope (j : ℕ) {a : ℝ} (ha : 0 < a) :
    (a + 1 - l) * (gx l j / ((j : ℝ) + (a + 1))) - a * (gx l j / ((j : ℝ) + a))
      = (j : ℝ) * gx l j / ((j : ℝ) + a)
        - ((j + 1 : ℕ) : ℝ) * gx l (j + 1) / (((j + 1 : ℕ) : ℝ) + a) := by
  push_cast
  rw [succ_mul_gx_succ]
  have e1 : (j : ℝ) + a ≠ 0 := by positivity
  have e2 : (j : ℝ) + (a + 1) ≠ 0 := by positivity
  have e3 : (j : ℝ) + 1 + a ≠ 0 := by positivity
  field_simp
  ring

/-- **The recurrence** `(a + 1 - λ) F(a + 1) = a F(a)`. -/
theorem rowSum_add_one (h0 : 0 < l) (h1 : l < 1) {a : ℝ} (ha : 0 < a) :
    (a + 1 - l) * rowSum l (a + 1) = a * rowSum l a := by
  have h2 := (((summable_gx_div_add h0 h1 (by linarith : 0 < a + 1)).hasSum.mul_left
    (a + 1 - l)).sub ((summable_gx_div_add h0 h1 ha).hasSum.mul_left a)).tendsto_sum_nat
  simp only [gx_div_telescope _ ha] at h2
  have h3 : ∀ N : ℕ, ∑ j ∈ range N, ((j : ℝ) * gx l j / ((j : ℝ) + a)
      - ((j + 1 : ℕ) : ℝ) * gx l (j + 1) / (((j + 1 : ℕ) : ℝ) + a))
      = -((N : ℝ) * gx l N / ((N : ℝ) + a)) := fun N => by
    rw [sum_range_sub' (fun j : ℕ => (j : ℝ) * gx l j / ((j : ℝ) + a))]
    simp
  simp only [h3] at h2
  have h4 : Tendsto (fun N : ℕ => (N : ℝ) * gx l N / ((N : ℝ) + a)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_) (tendsto_gx h0 h1)
    · have hx := gx_pos l h0 N
      positivity
    · have hx := gx_pos l h0 N
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have h5 := h4.neg
  rw [neg_zero] at h5
  have := tendsto_nhds_unique h2 h5
  rw [rowSum, rowSum]
  linarith

/-! ### Two evaluations -/

/-- `F(1) = 1 / (1 - λ)`. -/
lemma mul_rowSum_one (h0 : 0 < l) (h1 : l < 1) : (1 - l) * rowSum l 1 = 1 := by
  have h2 := ((summable_gx_div_add h0 h1 one_pos).hasSum.mul_left (1 - l)).tendsto_sum_nat
  simp only [← mul_sum, sum_gx_div_add_one] at h2
  have h3 : Tendsto (fun N => 1 - gx l N) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_gx h0 h1)
  rw [sub_zero] at h3
  exact tendsto_nhds_unique h2 h3

/-- `F(N) = 1 / (N y_N)` for `N ≥ 1`, with `N + 1` in place of `N`. -/
lemma mul_gy_mul_rowSum (h0 : 0 < l) (h1 : l < 1) (N : ℕ) :
    ((N : ℝ) + 1) * gy l (N + 1) * rowSum l ((N : ℝ) + 1) = 1 := by
  rw [succ_mul_gy_succ]
  induction N with
  | zero => simpa [gy_zero] using mul_rowSum_one h0 h1
  | succ N ih =>
    have h := rowSum_add_one h0 h1 (a := (N : ℝ) + 1) (by positivity)
    push_cast
    calc ((N : ℝ) + 1 + 1 - l) * gy l (N + 1) * rowSum l (N + 1 + 1)
        = gy l (N + 1) * (((N : ℝ) + 1 + 1 - l) * rowSum l (N + 1 + 1)) := by ring
      _ = (((N : ℝ) + 1) * gy l (N + 1)) * rowSum l (N + 1) := by rw [h]; ring
      _ = 1 := by rw [succ_mul_gy_succ, ih]

/-- `F(N) = 1 / (N y_N)` for `N ≥ 1`. -/
theorem rowSum_natCast (h0 : 0 < l) (h1 : l < 1) {N : ℕ} (hN : 1 ≤ N) :
    rowSum l N = 1 / (N * gy l N) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h := mul_gy_mul_rowSum h0 h1 m
  have hy := gy_pos l h1 (m + 1)
  push_cast
  rw [eq_div_iff (by positivity)]
  linarith

/-- `F(i + λ) = F(λ) x_i`: the vector `H_λ x` is a multiple of `x`. -/
theorem rowSum_add_self (h0 : 0 < l) (h1 : l < 1) (i : ℕ) :
    rowSum l ((i : ℝ) + l) = rowSum l l * gx l i := by
  induction i with
  | zero => simp [gx_zero]
  | succ i ih =>
    have h := rowSum_add_one h0 h1 (a := (i : ℝ) + l) (by positivity)
    have hx := succ_mul_gx_succ l i
    apply mul_left_cancel₀ (show (i : ℝ) + 1 ≠ 0 by positivity)
    push_cast
    rw [show (i : ℝ) + 1 + l = i + l + 1 by ring]
    calc ((i : ℝ) + 1) * rowSum l (i + l + 1) = ((i : ℝ) + l + 1 - l) * rowSum l (i + l + 1) := by
          ring
      _ = (i + l) * rowSum l (i + l) := h
      _ = rowSum l l * ((i + l) * gx l i) := by rw [ih]; ring
      _ = _ := by rw [← hx]; ring

/-! ### The constant -/

/-- `(N + λ) x_N y_N = λ ∏_{t ≤ N} (1 - λ² / t²)`. -/
lemma mul_gx_mul_gy_eq_prod (N : ℕ) :
    ((N : ℝ) + l) * gx l N * gy l N = l * ∏ t ∈ range N, (1 - l ^ 2 / ((t : ℝ) + 1) ^ 2) := by
  induction N with
  | zero => simp [gx_zero, gy_zero]
  | succ N ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, gx_succ, gy_succ]
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `(N + λ) x_N y_N → sin(πλ)/π`: Euler's product for the sine. -/
lemma tendsto_add_mul_gx_mul_gy (l : ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ) + l) * gx l N * gy l N) atTop
      (𝓝 (Real.sin (π * l) / π)) := by
  refine ((Real.tendsto_euler_sin_prod l).div_const π).congr fun N => ?_
  rw [mul_gx_mul_gy_eq_prod]
  have := Real.pi_pos.ne'
  field_simp

/-- `N x_N y_N → sin(πλ)/π`. -/
lemma tendsto_mul_gx_mul_gy (h0 : 0 < l) :
    Tendsto (fun N : ℕ => (N : ℝ) * gx l N * gy l N) atTop (𝓝 (Real.sin (π * l) / π)) := by
  have h := (tendsto_add_mul_gx_mul_gy l).mul (tendsto_natCast_div_add_atTop l)
  rw [mul_one] at h
  refine h.congr fun N => ?_
  have : (N : ℝ) + l ≠ 0 := by positivity
  field_simp

/-- The squeeze `N / (N + 1 - λ) ≤ F(λ) N x_N y_N ≤ 1`. -/
lemma rowSum_squeeze (h0 : 0 < l) (h1 : l < 1) (N : ℕ) :
    (N : ℝ) / ((N : ℝ) + (1 - l)) ≤ rowSum l l * ((N : ℝ) * gx l N * gy l N) ∧
      rowSum l l * ((N : ℝ) * gx l N * gy l N) ≤ 1 := by
  constructor
  · have h := rowSum_anti h0 h1 (a := (N : ℝ) + l) (b := (N : ℝ) + 1) (by positivity) (by linarith)
    have hF := mul_gy_mul_rowSum h0 h1 N
    rw [succ_mul_gy_succ] at hF
    rw [rowSum_add_self h0 h1] at h
    have hy := gy_pos l h1 N
    have hN : (0 : ℝ) < (N : ℝ) + 1 - l := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    rw [← add_sub_assoc, div_le_iff₀ hN]
    calc (N : ℝ) = N * (((N : ℝ) + 1 - l) * gy l N * rowSum l (N + 1)) := by rw [hF, mul_one]
      _ ≤ N * (((N : ℝ) + 1 - l) * gy l N * (rowSum l l * gx l N)) := by gcongr
      _ = _ := by ring
  · rcases N with _ | m
    · simp
    · have h := rowSum_anti h0 h1 (a := (m : ℝ) + 1) (b := ((m + 1 : ℕ) : ℝ) + l) (by positivity)
        (by push_cast; linarith)
      have hF := mul_gy_mul_rowSum h0 h1 m
      rw [rowSum_add_self h0 h1] at h
      have hy := gy_pos l h1 (m + 1)
      calc rowSum l l * (((m + 1 : ℕ) : ℝ) * gx l (m + 1) * gy l (m + 1))
          = ((m : ℝ) + 1) * gy l (m + 1) * (rowSum l l * gx l (m + 1)) := by push_cast; ring
        _ ≤ ((m : ℝ) + 1) * gy l (m + 1) * rowSum l (m + 1) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 1 := hF

/-- **The constant**: `F(λ) = π csc(πλ)`. -/
theorem rowSum_self (h0 : 0 < l) (h1 : l < 1) : rowSum l l = π / Real.sin (π * l) := by
  have hsin : 0 < Real.sin (π * l) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hlim := (tendsto_mul_gx_mul_gy h0).const_mul (rowSum l l)
  have h : rowSum l l * (Real.sin (π * l) / π) = 1 :=
    le_antisymm (le_of_tendsto' hlim fun N => (rowSum_squeeze h0 h1 N).2)
      (le_of_tendsto_of_tendsto' (tendsto_natCast_div_add_atTop (1 - l)) hlim fun N =>
        (rowSum_squeeze h0 h1 N).1)
  have hpi := Real.pi_pos.ne'
  rw [eq_div_iff hsin.ne']
  field_simp at h
  linarith

/-! ### The identity -/

/-- **The eigenvector identity** (paper Proposition `exact-eig`): for every `0 < λ < 1`,
`∑ j, x_j / (i + j + λ) = π csc(πλ) x_i`. -/
theorem hasSum_gx_div (h0 : 0 < l) (h1 : l < 1) (i : ℕ) :
    HasSum (fun j : ℕ => gx l j / ((i : ℝ) + (j : ℝ) + l))
      (π / Real.sin (π * l) * gx l i) := by
  have h := (summable_gx_div_add h0 h1 (by positivity : 0 < (i : ℝ) + l)).hasSum
  rw [← rowSum, rowSum_add_self h0 h1, rowSum_self h0 h1] at h
  refine HasSum.congr_fun h fun j => ?_
  congr 1
  ring

end HilbertPi.General
