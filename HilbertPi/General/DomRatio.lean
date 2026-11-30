/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.Domination
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The ratio `R_n(k)` (paper Theorem `dom-gen`)

For `k = i + j < n` we have `M_n[i,j] = (sin(πλ)/π) R_n(k) / (k+λ)`, where

  `R_n(k) = ∏_{n-k ≤ t < n} (1 - λ/t)⁻¹ * ∏_{t ≥ n} (1 - λ²/t²)⁻¹`     (`domRatio`).

No factor is less than `1`, so `R_n(k) ≥ 1`. Moreover `R_n(k)` is strictly decreasing in `n`,
and Bernoulli's inequality gives `R_n(k) ≤ (n/(n-k-1))^λ`, so `R_n(k) → 1`.
-/

namespace HilbertPi.General

open Finset Filter Topology
open scoped Real

variable {l : ℝ}

/-- `y_n = y_m ∏_{m < t ≤ n} (1 - λ/t)` for `m ≤ n`. -/
lemma gy_mul_prod_Ico (l : ℝ) (m k : ℕ) :
    gy l m * ∏ t ∈ Ico (m + 1) (m + k + 1), (1 - l / (t : ℝ)) = gy l (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by ring, prod_Ico_succ_top (by omega), ← mul_assoc,
      ih, show m + (k + 1) = m + k + 1 by ring, gy_succ]
    push_cast
    have : (m : ℝ) + k + 1 ≠ 0 := by positivity
    field_simp

/-- `R_n(k) = ∏_{n-k ≤ t < n} (1 - λ/t)⁻¹ * ∏_{t ≥ n} (1 - λ²/t²)⁻¹` (paper Theorem
`dom-gen`). -/
noncomputable def domRatio (l : ℝ) (n k : ℕ) : ℝ :=
  (∏ t ∈ Ico (n - k) n, (1 - l / (t : ℝ))⁻¹) * ∏' t : ℕ, (1 - l ^ 2 / ((n : ℝ) + t) ^ 2)⁻¹

/-- `R_n(k) = u_{n-1} / (sin(πλ)/π) * (y_{n-1-k} / y_{n-1})`, with `n = m + k + 1`. -/
lemma domRatio_eq (h0 : 0 < l) (h1 : l < 1) (m k : ℕ) :
    domRatio l (m + k + 1) k
      = gu l (m + k) / (Real.sin (π * l) / π) * (gy l m / gy l (m + k)) := by
  rw [domRatio, show m + k + 1 - k = m + 1 by omega, (hasProd_euler_tail_inv h0 h1 _).tprod_eq,
    ← gy_mul_prod_Ico l m k, prod_inv_distrib, div_mul_cancel_left₀ (gy_pos l h1 m).ne', mul_comm]

/-- `M_n[i,j] = (sin(πλ)/π) R_n(k)/(k+λ)` for `k = i + j < n` (paper Theorem `dom-gen`). -/
theorem M_eq_domRatio (h0 : 0 < l) (h1 : l < 1) {n i j : ℕ} (h : i + j < n) :
    M l n i j = Real.sin (π * l) / π * (domRatio l n (i + j) / (((i + j : ℕ) : ℝ) + l)) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + (i + j) + 1 := ⟨n - 1 - (i + j), by omega⟩
  rw [M_eq_gu l h0 h1 h, hm, domRatio_eq h0 h1, show m + (i + j) + 1 - 1 = m + (i + j) by omega,
    show m + (i + j) - (i + j) = m by omega]
  have hs := (sin_div_pi_pos h0 h1).ne'
  generalize Real.sin (π * l) / π = s at hs
  field_simp

/-- `R_n(k) ≥ 1` (paper Theorem `dom-gen`). -/
theorem one_le_domRatio (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) : 1 ≤ domRatio l n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - 1 - k, by omega⟩
  rw [domRatio_eq h0 h1]
  refine one_le_mul_of_one_le_of_one_le ?_ ?_
  · rw [one_le_div (sin_div_pi_pos h0 h1)]
    exact sin_div_pi_le_gu h0 h1 _
  · rw [one_le_div (gy_pos l h1 _)]
    exact (gy_strictAnti h0 h1).antitone (Nat.le_add_right _ _)

/-- `R_{n+1}(k) / R_n(k) = 1 - λ(k+λ)/(n(n-k))` (proof of paper Theorem `dom-gen`). -/
theorem domRatio_succ_div (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    domRatio l (n + 1) k / domRatio l n k = 1 - l * (k + l) / (n * ((n : ℝ) - k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - 1 - k, by omega⟩
  rw [show m + k + 1 + 1 = (m + 1) + k + 1 by ring, domRatio_eq h0 h1, domRatio_eq h0 h1,
    show m + 1 + k = m + k + 1 by ring, gu_succ, gy_succ l m, gy_succ l (m + k)]
  have hs := (sin_div_pi_pos h0 h1).ne'
  have hu := (gu_pos h0 h1 (m + k)).ne'
  have hy := (gy_pos l h1 m).ne'
  have hy' := (gy_pos l h1 (m + k)).ne'
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : (m : ℝ) + k + 1 - l ≠ 0 := by linarith
  have e2 : (m : ℝ) + k + 1 ≠ 0 := by positivity
  have e3 : (m : ℝ) + 1 ≠ 0 := by positivity
  have e4 : ((m + k + 1 : ℕ) : ℝ) - k = m + 1 := by push_cast; ring
  rw [e4]
  push_cast
  generalize Real.sin (π * l) / π = s at hs
  field_simp
  ring

/-- The same ratio in factored form: `R_{n+1}(k) / R_n(k) = (1 - λ/(n-k)) (1 + λ/n)`, and
`1 + λ/n = (1 - λ²/n²) / (1 - λ/n)`. -/
theorem domRatio_succ_div_eq_mul (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    domRatio l (n + 1) k / domRatio l n k = (1 - l / ((n : ℝ) - k)) * (1 + l / n) ∧
      domRatio l (n + 1) k / domRatio l n k
        = (1 - l / ((n : ℝ) - k)) / (1 - l / n) * (1 - l ^ 2 / (n : ℝ) ^ 2) := by
  rw [domRatio_succ_div h0 h1 h]
  have hn : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN : (n : ℝ) ≠ 0 := by linarith
  have hnk : (n : ℝ) - k ≠ 0 := by linarith
  have hnl : (n : ℝ) - l ≠ 0 := by linarith
  have e : (1 : ℝ) - l / n ≠ 0 := by
    have : l / n < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  constructor
  · field_simp
    ring
  · rw [div_mul_eq_mul_div, eq_div_iff e]
    field_simp
    ring

/-- `R_n(k)` is strictly decreasing in `n` (paper Theorem `dom-gen`). -/
theorem domRatio_succ_lt (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    domRatio l (n + 1) k < domRatio l n k := by
  have hR : 0 < domRatio l n k := one_pos.trans_le (one_le_domRatio h0 h1 h)
  rw [← div_lt_one hR, domRatio_succ_div h0 h1 h]
  have hn : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ k := by positivity
  have hN : (0 : ℝ) < n := by linarith
  have hnk : (0 : ℝ) < (n : ℝ) - k := by linarith
  have : 0 < l * (k + l) / (n * ((n : ℝ) - k)) := by positivity
  linarith

/-- `R_n(k)` is the limit of the partial products in its definition. -/
theorem tendsto_prod_domRatio (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    Tendsto (fun N => (∏ t ∈ Ico (n - k) n, (1 - l / (t : ℝ))⁻¹) *
      ∏ t ∈ Ico n (n + N), (1 - l ^ 2 / (t : ℝ) ^ 2)⁻¹) atTop (𝓝 (domRatio l n k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Tendsto.const_mul _ ?_
  have := (hasProd_euler_tail_inv h0 h1 m).multipliable.hasProd.tendsto_prod_nat
  refine this.congr fun N => ?_
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  simp only [Nat.cast_add]

/-! ### Strict monotonicity of the entries -/

/-- `M_{n+1}[i,j] < M_n[i,j]` for `i + j < n` (paper Theorem `dom-gen`). -/
theorem M_succ_lt (h0 : 0 < l) (h1 : l < 1) {n i j : ℕ} (h : i + j < n) :
    M l (n + 1) i j < M l n i j := by
  rw [M_eq_domRatio h0 h1 (by omega : i + j < n + 1), M_eq_domRatio h0 h1 h]
  have hk : (0 : ℝ) < ((i + j : ℕ) : ℝ) + l := by positivity
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (domRatio_succ_lt h0 h1 h) hk) (sin_div_pi_pos h0 h1)

/-- `n ↦ M_n[i,j]` is strictly decreasing for `n > i + j` (paper Theorem `dom-gen`). -/
theorem M_strictAntiOn (h0 : 0 < l) (h1 : l < 1) (i j : ℕ) :
    StrictAntiOn (fun n => M l n i j) (Set.Ioi (i + j)) := by
  intro a ha b _ hab
  have ha' : i + j < a := ha
  have h : ∀ p, M l (a + (p + 1)) i j < M l a i j := fun p => by
    induction p with
    | zero => exact M_succ_lt h0 h1 ha'
    | succ p ih => exact (M_succ_lt h0 h1 (by omega : i + j < a + (p + 1))).trans ih
  obtain ⟨p, rfl⟩ : ∃ p, b = a + (p + 1) := ⟨b - a - 1, by omega⟩
  exact h p

/-! ### The rate, from Bernoulli's inequality -/

/-- `((t-1)/t)^λ ≤ 1 - λ/t` for `t ≥ 1`. -/
lemma sub_one_div_rpow_le (h0 : 0 < l) (h1 : l < 1) {t : ℕ} (ht : 1 ≤ t) :
    (((t : ℝ) - 1) / t) ^ l ≤ 1 - l / t := by
  have h2 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h := one_sub_rpow_le h0 h1 (s := 1 / (t : ℝ)) (by
    rw [div_le_one (by linarith)]
    linarith)
  rw [mul_one_div] at h
  rwa [sub_div, div_self (by linarith)]

/-- `((t-1)(t+1)/t²)^λ ≤ 1 - λ/t² ≤ 1 - λ²/t²` for `t ≥ 1`. -/
lemma sub_one_mul_add_one_div_rpow_le (h0 : 0 < l) (h1 : l < 1) {t : ℕ} (ht : 1 ≤ t) :
    (((t : ℝ) - 1) * (t + 1) / (t : ℝ) ^ 2) ^ l ≤ 1 - l / (t : ℝ) ^ 2 ∧
      1 - l / (t : ℝ) ^ 2 ≤ 1 - l ^ 2 / (t : ℝ) ^ 2 := by
  have h2 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  have h := one_sub_rpow_le h0 h1 (s := 1 / (t : ℝ) ^ 2) (by
    rw [div_le_one hp]
    nlinarith)
  rw [mul_one_div] at h
  constructor
  · rwa [show ((t : ℝ) - 1) * (t + 1) / (t : ℝ) ^ 2 = 1 - 1 / (t : ℝ) ^ 2 by
      field_simp
      ring]
  · have h3 : l ^ 2 / (t : ℝ) ^ 2 ≤ l / (t : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) hp.le
    linarith

/-- `y_m (m/(m+k))^λ ≤ y_{m+k}` for `m ≥ 1`. -/
lemma gy_mul_rpow_le (h0 : 0 < l) (h1 : l < 1) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    gy l m * ((m : ℝ) / ((m : ℝ) + k)) ^ l ≤ gy l (m + k) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  induction k with
  | zero => simp [div_self (show (m : ℝ) ≠ 0 by linarith)]
  | succ k ih =>
    rw [← add_assoc, gy_succ]
    have hp : (0 : ℝ) < (m : ℝ) + k := by positivity
    have e : (m : ℝ) / ((m : ℝ) + (k + 1 : ℕ))
        = (m : ℝ) / ((m : ℝ) + k) * (1 - 1 / ((m : ℝ) + k + 1)) := by
      push_cast
      field_simp
      ring
    have hq : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) + k + 1) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    rw [e, Real.mul_rpow (by positivity) hq, ← mul_assoc]
    have hb := one_sub_rpow_le h0 h1 (s := 1 / ((m : ℝ) + k + 1)) (by linarith)
    have hy := gy_pos l h1 (m + k)
    refine mul_le_mul ih (hb.trans (le_of_eq ?_)) (by positivity) hy.le
    push_cast
    field_simp

/-- `u_m (m/(m+1))^λ ≤ sin(πλ)/π` for `m ≥ 1`. -/
lemma gu_mul_rpow_le (h0 : 0 < l) (h1 : l < 1) {m : ℕ} (hm : 1 ≤ m) :
    gu l m * ((m : ℝ) / ((m : ℝ) + 1)) ^ l ≤ Real.sin (π * l) / π := by
  have hmono : Monotone fun m : ℕ =>
      gu l (m + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)) ^ l := by
    refine monotone_nat_of_le_succ fun m => ?_
    rw [gu_succ l (m + 1)]
    have hu := gu_pos h0 h1 (m + 1)
    push_cast
    have e : ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)
        = ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1 + 1 + 1) * (1 - 1 / ((m : ℝ) + 1 + 1) ^ 2) := by
      field_simp
      ring
    have hq : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) + 1 + 1) ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [e, Real.mul_rpow (by positivity) hq]
    have hb := one_sub_rpow_le h0 h1 (s := 1 / ((m : ℝ) + 1 + 1) ^ 2) (by linarith)
    have h2 : 1 - l * (1 / ((m : ℝ) + 1 + 1) ^ 2) ≤ 1 - l ^ 2 / ((m : ℝ) + 1 + 1) ^ 2 := by
      rw [mul_one_div]
      gcongr
      nlinarith
    calc gu l (m + 1) * ((((m : ℝ) + 1 + 1) / ((m : ℝ) + 1 + 1 + 1)) ^ l
          * (1 - 1 / ((m : ℝ) + 1 + 1) ^ 2) ^ l)
        ≤ gu l (m + 1) * ((((m : ℝ) + 1 + 1) / ((m : ℝ) + 1 + 1 + 1)) ^ l
          * (1 - l ^ 2 / ((m : ℝ) + 1 + 1) ^ 2)) := by
          gcongr
          exact hb.trans h2
      _ = _ := by ring
  have hlim : Tendsto (fun m : ℕ => gu l (m + 1) * (((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)) ^ l)
      atTop (𝓝 (Real.sin (π * l) / π)) := by
    have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := (Real.continuousAt_rpow_const 1 l (Or.inl one_ne_zero)).tendsto.comp h
    have h3 := ((tendsto_gu l).comp (tendsto_add_atTop_nat 1)).mul h2
    rw [Real.one_rpow, mul_one] at h3
    refine h3.congr fun m => ?_
    simp [Function.comp_def]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have := hmono.ge_of_tendsto hlim m
  push_cast
  exact this

/-- `R_n(k) ≤ (n/(n-k-1))^λ` for `k ≤ n - 2` (paper Theorem `dom-gen`). -/
theorem domRatio_le (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k + 2 ≤ n) :
    domRatio l n k ≤ ((n : ℝ) / ((n : ℝ) - k - 1)) ^ l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - 1 - k, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs := sin_div_pi_pos h0 h1
  have hu := gu_mul_rpow_le h0 h1 (m := m + k) (by omega)
  have hy := gy_mul_rpow_le h0 h1 hm k
  have hy0 := gy_pos l h1 (m + k)
  rw [domRatio_eq h0 h1]
  have e : ((m + k + 1 : ℕ) : ℝ) / (((m + k + 1 : ℕ) : ℝ) - k - 1)
      = (((m + k : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) + 1))⁻¹ * ((m : ℝ) / ((m : ℝ) + k))⁻¹ := by
    push_cast
    have : (m : ℝ) + k + 1 - k - 1 = m := by ring
    rw [this]
    field_simp
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
    Real.inv_rpow (by positivity)]
  refine mul_le_mul ?_ ?_ (div_nonneg (gy_pos l h1 m).le hy0.le) (by positivity)
  · rw [div_le_iff₀ hs, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hu
  · rw [div_le_iff₀ hy0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hy

/-- `R_n(k) → 1` (paper Theorem `dom-gen`). -/
theorem tendsto_domRatio (h0 : 0 < l) (h1 : l < 1) (k : ℕ) :
    Tendsto (fun n => domRatio l n k) atTop (𝓝 1) := by
  have hup : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - k - 1)) ^ l) atTop (𝓝 1) := by
    have h := tendsto_natCast_div_add_atTop (-((k : ℝ) + 1))
    have h2 := (Real.continuousAt_rpow_const 1 l (Or.inl one_ne_zero)).tendsto.comp h
    rw [Real.one_rpow] at h2
    refine h2.congr fun n => ?_
    rw [Function.comp_apply]
    congr 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop k] with n hn
    exact one_le_domRatio h0 h1 hn
  · filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    exact domRatio_le h0 h1 hn

/-- **Pointwise limit** (paper Theorem `dom-gen`): the majorant entries
decrease to the Hilbert entries. -/
lemma M_tendsto (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (i j : ℕ) :
    Tendsto (fun n => M l n i j) atTop
      (𝓝 ((Real.sin (π * l) / π) * (1 / (((i + j : ℕ) : ℝ) + l)))) := by
  have h := ((tendsto_domRatio hl0 hl1 (i + j)).div_const (((i + j : ℕ) : ℝ) + l)).const_mul
    (Real.sin (π * l) / π)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (i + j)] with n hn
  exact (M_eq_domRatio hl0 hl1 hn).symm

end HilbertPi.General
