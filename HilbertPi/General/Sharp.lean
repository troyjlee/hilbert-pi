/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.DomRatio
import HilbertPi.General.Eigenvector
import HilbertPi.General.Main
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sharpness of Schur's bound on `ℓ²` (paper Section 5)

For `0 < λ < 1/2` the eigenvector `gx λ` is square-summable and satisfies the
exact identity `∑' j, gx_j /(i+j+λ) = (π/sin πλ) gx_i` (`hasSum_gx_div`), so the
constant `π csc(πλ)` is attained.

The square-summability comes from the decay bound `x_m ≤ (m+1)^{λ-1}`
(`gx_le_add_one_rpow`).
-/

namespace HilbertPi.General

open Real Finset

variable (l : ℝ)

/-- `gx λ (i + j) ≤ gx λ j`. -/
lemma gx_add_le (hl0 : 0 < l) (hl1 : l < 1) (i j : ℕ) : gx l (i + j) ≤ gx l j :=
  gx_antitone l hl0 hl1 (by omega : j ≤ i + j)

/-- `gx λ` is square-summable for `0 < λ < 1/2`. -/
lemma gx_sq_summable (hl0 : 0 < l) (hl1 : l < 1 / 2) :
    Summable (fun j => (gx l j) ^ 2) := by
  have hp : (1 : ℝ) < 2 - 2 * l := by linarith
  have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 - 2 * l)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (summable_one_div_nat_rpow.mpr hp).comp_injective (add_left_injective 1)
  refine hshift.of_nonneg_of_le (fun j => sq_nonneg _) fun j => ?_
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine (pow_le_pow_left₀ (gx_pos l hl0 j).le
    (gx_le_add_one_rpow hl0 (by linarith) j) 2).trans (le_of_eq ?_)
  rw [one_div, ← Real.rpow_neg hj.le, ← Real.rpow_natCast, ← Real.rpow_mul hj.le]
  congr 1
  push_cast
  ring

/-! ### Monotonicity of `M` in `n`, and the uniform envelope -/

/-- Boundary value: `M l (i+j+1) i j = gx l (i+j)` (paper: "taking `n=k+1`"). -/
lemma M_succ_eq (hl0 : 0 < l) (hl1 : l < 1) (i j : ℕ) : M l (i + j + 1) i j = gx l (i + j) := by
  rw [M_closed l hl0 hl1 (show i + j < i + j + 1 by omega),
    show i + j + 1 - 1 - (i + j) = 0 by omega, show i + j + 1 - 1 = i + j by omega, gy_zero,
    show ((i + j + 1 : ℕ) : ℝ) - 1 = ((i + j : ℕ) : ℝ) by push_cast; ring,
    div_self (by positivity : ((i + j : ℕ) : ℝ) + l ≠ 0), one_mul, one_mul]

/-- `M` is nonincreasing in `n` (paper: `R_{n+1}(k)/R_n(k) < 1`). -/
lemma M_step (hl0 : 0 < l) (hl1 : l < 1) (i j n : ℕ) (h : i + j < n) :
    M l (n + 1) i j ≤ M l n i j := by
  have hnpos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hknk : ((i + j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : (i + j) + 1 ≤ n)
  have hN : (0 : ℝ) < (n : ℝ) := by linarith
  have hNK : (0 : ℝ) < (n : ℝ) - ((i + j : ℕ) : ℝ) := by linarith
  have hNKl : (0 : ℝ) < (n : ℝ) - ((i + j : ℕ) : ℝ) - l := by linarith
  have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hc2 : ((n - 1 - (i + j) : ℕ) : ℝ) = (n : ℝ) - ((i + j : ℕ) : ℝ) - 1 := by
    rw [show n - 1 - (i + j) = n - ((i + j) + 1) by omega,
      Nat.cast_sub (by omega : (i + j) + 1 ≤ n)]
    push_cast; ring
  -- closed forms
  have hMn := M_closed l hl0 hl1 h
  have hMn1 := M_closed l hl0 hl1 (show i + j < n + 1 by omega)
  rw [show n + 1 - 1 - (i + j) = n - (i + j) by omega, show n + 1 - 1 = n by omega,
    show ((n + 1 : ℕ) : ℝ) - 1 + l = (n : ℝ) + l by push_cast; ring] at hMn1
  have hNne : (n : ℝ) ≠ 0 := ne_of_gt hN
  have hNKne : (n : ℝ) - ((i + j : ℕ) : ℝ) ≠ 0 := ne_of_gt hNK
  have hKl : (0 : ℝ) < ((i + j : ℕ) : ℝ) + l := by positivity
  have hKlne : ((i + j : ℕ) : ℝ) + l ≠ 0 := ne_of_gt hKl
  -- gx, gy successor ratios
  have hgxn : gx l n = gx l (n - 1) * (((n : ℝ) - 1 + l) / (n : ℝ)) := by
    have hs := gx_succ l (n - 1)
    rw [show n - 1 + 1 = n by omega, hc1, show ((n : ℝ) - 1) + 1 = (n : ℝ) by ring] at hs
    exact hs
  have hgyn : gy l (n - (i + j))
      = gy l (n - 1 - (i + j))
        * (((n : ℝ) - ((i + j : ℕ) : ℝ) - l) / ((n : ℝ) - ((i + j : ℕ) : ℝ))) := by
    have hs := gy_succ l (n - 1 - (i + j))
    rw [show n - 1 - (i + j) + 1 = n - (i + j) by omega, hc2,
      show ((n : ℝ) - ((i + j : ℕ) : ℝ) - 1) + 1 - l = (n : ℝ) - ((i + j : ℕ) : ℝ) - l by ring,
      show ((n : ℝ) - ((i + j : ℕ) : ℝ) - 1) + 1 = (n : ℝ) - ((i + j : ℕ) : ℝ) by ring] at hs
    exact hs
  rw [hMn1, hgxn, hgyn, hMn]
  have hG : 0 ≤ gy l (n - 1 - (i + j)) * gx l (n - 1) :=
    mul_nonneg (gy_pos l hl1 _).le (gx_pos l hl0 _).le
  have key : ((n : ℝ) + l) / (((i + j : ℕ) : ℝ) + l)
        * (gy l (n - 1 - (i + j))
            * (((n : ℝ) - ((i + j : ℕ) : ℝ) - l) / ((n : ℝ) - ((i + j : ℕ) : ℝ)))
          * (gx l (n - 1) * (((n : ℝ) - 1 + l) / (n : ℝ))))
      = ((n : ℝ) - 1 + l) / (((i + j : ℕ) : ℝ) + l) * (gy l (n - 1 - (i + j)) * gx l (n - 1))
        * (((n : ℝ) + l) * ((n : ℝ) - ((i + j : ℕ) : ℝ) - l)
            / ((n : ℝ) * ((n : ℝ) - ((i + j : ℕ) : ℝ)))) := by
    field_simp
  rw [key]
  have hbase : 0 ≤ ((n : ℝ) - 1 + l) / (((i + j : ℕ) : ℝ) + l)
      * (gy l (n - 1 - (i + j)) * gx l (n - 1)) :=
    mul_nonneg (div_nonneg (by linarith) hKl.le) hG
  have hfac : ((n : ℝ) + l) * ((n : ℝ) - ((i + j : ℕ) : ℝ) - l)
      / ((n : ℝ) * ((n : ℝ) - ((i + j : ℕ) : ℝ))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [hKl, hNKl, hN, hNK]
  exact mul_le_of_le_one_right hbase hfac

/-- **Uniform envelope** (paper: `M_n[i,j] ≤ x_{i+j}`): the majorant entries are
bounded, uniformly in `n`, by the eigenvector. -/
lemma M_le_gx (hl0 : 0 < l) (hl1 : l < 1) (i j n : ℕ) : M l n i j ≤ gx l (i + j) := by
  rcases Nat.lt_or_ge (i + j) n with hn | hn
  · -- i+j < n: descend from M_{i+j+1} = gx_{i+j}
    have hmono : ∀ p, M l (i + j + 1 + p) i j ≤ M l (i + j + 1) i j := by
      intro p
      induction p with
      | zero => simp
      | succ q ih =>
        refine le_trans ?_ ih
        rw [show i + j + 1 + (q + 1) = (i + j + 1 + q) + 1 by ring]
        exact M_step l hl0 hl1 i j (i + j + 1 + q) (by omega)
    have hp : n = i + j + 1 + (n - (i + j + 1)) := by omega
    rw [hp]
    exact (hmono (n - (i + j + 1))).trans (le_of_eq (M_succ_eq l hl0 hl1 i j))
  · rw [M_eq_zero l hn]; exact (gx_pos l hl0 _).le

/-! ### The eigenvector identity on `ℓ²` (paper Proposition `exact-eig`) -/

/-- **Exact eigenvector identity**: for `0 < λ < 1/2`,
`∑' j, gx_j / (i+j+λ) = (π/sin πλ) gx_i`. This is `hasSum_gx_div`, which holds for every
`0 < λ < 1`. -/
lemma eigen_identity (hl0 : 0 < l) (hl1 : l < 1 / 2) (i : ℕ) :
    ∑' j, gx l j / ((i : ℝ) + (j : ℝ) + l) = (π / Real.sin (π * l)) * gx l i :=
  (hasSum_gx_div hl0 (by linarith) i).tsum_eq

/-! ### The norm is attained (paper Proposition `exact-eig`, conclusion) -/

/-- The double series `∑ gx_i gx_j /(i+j+λ)` is summable for `0 < λ < 1/2`. -/
lemma gx_double_summable (hl0 : 0 < l) (hl1 : l < 1 / 2) :
    Summable (fun q : ℕ × ℕ => gx l q.1 * gx l q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + l)) := by
  have hl1' : l < 1 := by linarith
  have hsinpos := sin_pi_mul_pos l hl0 hl1'
  have hθ : 0 < π / Real.sin (π * l) := div_pos Real.pi_pos hsinpos
  have hsq := gx_sq_summable l hl0 hl1
  have hfnn : ∀ q : ℕ × ℕ, 0 ≤ gx l q.1 * gx l q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + l) := fun q =>
    div_nonneg (mul_nonneg (gx_pos l hl0 _).le (gx_pos l hl0 _).le)
      (le_of_lt (show (0:ℝ) < (q.1 : ℝ) + (q.2 : ℝ) + l by positivity))
  refine summable_of_sum_le (c := (π / Real.sin (π * l)) * ∑' i, (gx l i) ^ 2) hfnn (fun s => ?_)
  set N : ℕ := 1 + s.sup (fun q => max q.1 q.2) with hN
  have hsub : s ⊆ Finset.range N ×ˢ Finset.range N := by
    intro q hq
    have h1 : q.1 ≤ s.sup (fun q => max q.1 q.2) :=
      le_trans (le_max_left _ _) (Finset.le_sup (f := fun q => max q.1 q.2) hq)
    have h2 : q.2 ≤ s.sup (fun q => max q.1 q.2) :=
      le_trans (le_max_right _ _) (Finset.le_sup (f := fun q => max q.1 q.2) hq)
    simp only [Finset.mem_product, Finset.mem_range]; omega
  have hsqnn : (0 : ℝ) ≤ ∑ i ∈ range N, (gx l i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc ∑ q ∈ s, gx l q.1 * gx l q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + l)
      ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, gx l q.1 * gx l q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + l) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hfnn q
    _ = ∑ i ∈ range N, ∑ j ∈ range N, gx l i * gx l j / ((i : ℝ) + (j : ℝ) + l) := by
        rw [Finset.sum_product]
    _ ≤ (π / Real.sin (π * l)) * Real.sqrt (∑ i ∈ range N, (gx l i) ^ 2)
          * Real.sqrt (∑ j ∈ range N, (gx l j) ^ 2) :=
        schur_inequality_finite l hl0 hl1' N (gx l) (gx l)
    _ = (π / Real.sin (π * l)) * ∑ i ∈ range N, (gx l i) ^ 2 := by
        rw [mul_assoc, Real.mul_self_sqrt hsqnn]
    _ ≤ (π / Real.sin (π * l)) * ∑' i, (gx l i) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hθ.le
        exact Summable.sum_le_tsum _ (fun i _ => sq_nonneg _) hsq

/-- **The norm is attained** (paper Proposition `exact-eig`): the Rayleigh quotient
of `H_λ` at the eigenvector `gx λ` equals `π csc(πλ)`. -/
lemma rayleigh (hl0 : 0 < l) (hl1 : l < 1 / 2) :
    ∑' q : ℕ × ℕ, gx l q.1 * gx l q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + l)
      = (π / Real.sin (π * l)) * ∑' i, (gx l i) ^ 2 := by
  have hds := gx_double_summable l hl0 hl1
  rw [Summable.tsum_prod' hds (fun i => hds.prod_factor i)]
  calc ∑' i, ∑' j, gx l i * gx l j / ((i : ℝ) + (j : ℝ) + l)
      = ∑' i, gx l i * (∑' j, gx l j / ((i : ℝ) + (j : ℝ) + l)) := by
        refine tsum_congr (fun i => ?_)
        simp_rw [mul_div_assoc]
        rw [tsum_mul_left]
    _ = ∑' i, (π / Real.sin (π * l)) * (gx l i) ^ 2 := by
        refine tsum_congr (fun i => ?_)
        rw [eigen_identity l hl0 hl1 i]; ring
    _ = (π / Real.sin (π * l)) * ∑' i, (gx l i) ^ 2 := tsum_mul_left

/-- **Sharpness of Schur's bound** (paper Section 5): for `0 < λ < 1/2` the
constant `π csc(πλ)` is attained — the square-summable eigenvector `gx λ` (which
is nonzero) realizes the Rayleigh quotient `π csc(πλ)`. Together with
`schur_inequality_finite` this shows `π csc(πλ)` is the exact operator norm. -/
theorem schur_norm_attained (hl0 : 0 < l) (hl1 : l < 1 / 2) :
    (∑' q : ℕ × ℕ, gx l q.1 * gx l q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + l))
        = (π / Real.sin (π * l)) * ∑' i, (gx l i) ^ 2
      ∧ 0 < ∑' i, (gx l i) ^ 2 :=
  by
  refine ⟨rayleigh l hl0 hl1, ?_⟩
  have h1 := Summable.sum_le_tsum ({0} : Finset ℕ) (fun i _ => sq_nonneg (gx l i))
    (gx_sq_summable l hl0 hl1)
  rw [Finset.sum_singleton, gx_zero] at h1
  norm_num at h1
  linarith

end HilbertPi.General
