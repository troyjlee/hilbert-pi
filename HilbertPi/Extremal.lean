/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.EigenMatrix
import HilbertPi.SchurTest
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The extremal property of `M` (paper Proposition `prop:extremal`, after Landau)

Let `B[i,j] = h (i+j)` be a real `n × n` Hankel matrix of spectral norm at most
`1` whose entries below the anti-diagonal are nonnegative. Then the sum of its
first row is at most Landau's constant `∑ m < n, x m ^ 2`, and equality holds
only for `B = M n`. The entries on and above the anti-diagonal may have any
sign.

* `sum_profile_le` — the bound;
* `sum_profile_eq_iff` — equality holds if and only if `B = M n`;
* `norm_majorant` — `‖M n‖ = 1`, the norm statement of paper Theorem 4;
* `isGreatest_landau` — Landau's constant is the greatest first-row sum;
* `exists_neg_tail` — for `n = 2` the sign condition below the anti-diagonal
  cannot be dropped.

The spectral norm is Mathlib's operator norm of the matrix as a continuous
linear map of Euclidean space.
-/

namespace HilbertPi

open Finset

/-- The real `n × n` Hankel matrix with profile `h`: its `(i, j)` entry is
`h (i + j)`. Only `h 0, …, h (2n - 2)` matter. -/
def hankel (n : ℕ) (h : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => h (i + j)

/-- The spectral norm of a real square matrix. -/
noncomputable def specNorm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B‖

/-- The matrix `M n` of the paper as a Mathlib matrix. -/
noncomputable def majorant (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => M n i j

/-- The profile of `M n`. -/
noncomputable def majorantProfile (n k : ℕ) : ℝ := A n k - A n (k + 1)

/-- The hypotheses of the extremal property: spectral norm at most `1`, and
nonnegative entries below the anti-diagonal. -/
structure Admissible (n : ℕ) (h : ℕ → ℝ) : Prop where
  norm_le : specNorm (hankel n h) ≤ 1
  tail_nonneg : ∀ k, n ≤ k → k + 2 ≤ 2 * n → 0 ≤ h k

/-- Landau's constant `∑ m < n, x m ^ 2 = ∑ m < n, (C(2m, m) / 4^m) ^ 2`. -/
noncomputable def landau (n : ℕ) : ℝ := ∑ m ∈ range n, x m ^ 2

lemma hankel_majorantProfile (n : ℕ) : hankel n (majorantProfile n) = majorant n := rfl

/-! ### The spectral norm in coordinates -/

/-- A spectral norm bound, in coordinates. -/
lemma sum_sq_le_of_specNorm_le_one {n : ℕ} {h : ℕ → ℝ} (hB : specNorm (hankel n h) ≤ 1)
    (v : ℕ → ℝ) :
    ∑ i ∈ range n, (∑ j ∈ range n, h (i + j) * v j) ^ 2 ≤ ∑ j ∈ range n, v j ^ 2 := by
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n => v j with hw
  have h1 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hankel n h) w‖ ≤ ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_of_le_one_left (norm_nonneg w) hB)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  simpa [hw, hankel, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct,
    Finset.sum_range] using h2

/-- A coordinate bound gives a spectral norm bound. -/
lemma specNorm_le_one_of_sum_sq_le {n : ℕ} {h : ℕ → ℝ}
    (hB : ∀ v : ℕ → ℝ,
      ∑ i ∈ range n, (∑ j ∈ range n, h (i + j) * v j) ^ 2 ≤ ∑ j ∈ range n, v j ^ 2) :
    specNorm (hankel n h) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h1 := hB fun j => if hj : j < n then w ⟨j, hj⟩ else 0
  simpa [hankel, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Finset.sum_range] using h1

/-! ### The matrix `M n` is admissible -/

/-- The bilinear form of `M n` is bounded by the product of norms: the Schur
test with the eigenvector `x` (paper Theorem 4, the norm statement). -/
lemma M_bilin_le (n : ℕ) (u v : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, M n i j * (u i * v j)
      ≤ Real.sqrt (∑ i ∈ range n, u i ^ 2) * Real.sqrt (∑ j ∈ range n, v j ^ 2) := by
  have hrow : ∀ i, ∑ j ∈ range n, M n i j * x j ≤ 1 * x i := by
    intro i
    rw [one_mul]
    rcases lt_or_ge i n with hi | hi
    · exact (eig n i hi).le
    · rw [Finset.sum_eq_zero fun j _ => by rw [M_eq_zero (by omega), zero_mul]]
      exact x_nonneg i
  have hsymm : ∀ i j, M n i j = M n j i := fun i j => by
    simp only [M, Nat.add_comm i j]
  simpa using schur_test hsymm (M_nonneg n) x_pos hrow u v

lemma specNorm_majorant_le_one (n : ℕ) : specNorm (majorant n) ≤ 1 := by
  rw [← hankel_majorantProfile]
  refine specNorm_le_one_of_sum_sq_le fun v => ?_
  set y : ℕ → ℝ := fun i => ∑ j ∈ range n, majorantProfile n (i + j) * v j with hy
  set a : ℝ := ∑ i ∈ range n, y i ^ 2 with ha
  set b : ℝ := ∑ j ∈ range n, v j ^ 2 with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hform : ∑ i ∈ range n, ∑ j ∈ range n, M n i j * (y i * v j) = a := by
    rw [ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    conv_rhs => rw [hy]
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M, majorantProfile, hy]
    ring
  have h1 : a ≤ Real.sqrt a * Real.sqrt b := by
    have := M_bilin_le n y v
    rwa [hform] at this
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hb0
  · have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr hpos
    have h2 : Real.sqrt a ≤ Real.sqrt b := by
      refine le_of_mul_le_mul_left ?_ hs
      rwa [Real.mul_self_sqrt ha0]
    exact (Real.sqrt_le_sqrt_iff hb0).mp h2

lemma majorant_admissible (n : ℕ) : Admissible n (majorantProfile n) where
  norm_le := specNorm_majorant_le_one n
  tail_nonneg k hk _ := by
    rw [majorantProfile, A_eq_zero hk, A_eq_zero (by omega), sub_zero]

/-- The first row of `M n` telescopes to Landau's constant. -/
lemma sum_majorantProfile (n : ℕ) : ∑ k ∈ range n, majorantProfile n k = landau n := by
  simp only [majorantProfile]
  rw [Finset.sum_range_sub', A_eq_zero le_rfl, sub_zero, A, landau]
  simp [sq]

/-- **The norm of `M n`** (paper Theorem 4): `‖M n‖ = 1`. -/
theorem norm_majorant {n : ℕ} (hn : 0 < n) : specNorm (majorant n) = 1 := by
  refine le_antisymm (specNorm_majorant_le_one n) ?_
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n => x j with hw
  have hfix : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (majorant n) w = w := by
    ext i
    have h := eig n i i.isLt
    rw [Finset.sum_range] at h
    simpa [hw, majorant, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct] using h
  have hw0 : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    intro h0
    have : w ⟨0, hn⟩ = 0 := by rw [h0]; rfl
    simp [hw, x_zero] at this
  have h1 := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (majorant n)) w
  rw [hfix] at h1
  exact le_of_mul_le_mul_right (by simpa [specNorm] using h1) hw0

/-! ### The quadratic form at `x` -/

/-- The part of the form on and above the anti-diagonal is the first-row sum:
this is where the convolution identity is used. -/
lemma sum_upper (n : ℕ) (h : ℕ → ℝ) :
    ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 < n),
        h (p.1 + p.2) * (x p.1 * x p.2)
      = ∑ k ∈ range n, h k := by
  have hset : (range n ×ˢ range n).filter (fun p : ℕ × ℕ => p.1 + p.2 < n)
      = (range n).biUnion fun k => antidiagonal k := by
    ext p
    simp only [mem_filter, mem_product, mem_range, mem_biUnion, mem_antidiagonal]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨p.1 + p.2, h, rfl⟩
    · rintro ⟨k, hk, hp⟩
      omega
  have hdisj : (↑(range n) : Set ℕ).PairwiseDisjoint fun k => antidiagonal k := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb => hab ?_
    rw [mem_antidiagonal] at hpa hpb
    omega
  rw [hset, sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm : ∀ p ∈ antidiagonal k, h (p.1 + p.2) * (x p.1 * x p.2)
      = h k * (x p.1 * x p.2) := fun p hp => by rw [mem_antidiagonal.mp hp]
  rw [sum_congr rfl hterm, ← mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have := conv k
  simp only at this ⊢
  rw [this, mul_one]

/-- The quadratic form of `B` at `x`, split along the anti-diagonal. -/
lemma form_eq (n : ℕ) (h : ℕ → ℝ) :
    ∑ i ∈ range n, x i * ∑ j ∈ range n, h (i + j) * x j
      = ∑ k ∈ range n, h k
        + ∑ p ∈ (range n ×ˢ range n).filter (fun p => ¬ p.1 + p.2 < n),
            h (p.1 + p.2) * (x p.1 * x p.2) := by
  rw [← sum_upper n h, Finset.sum_filter_add_sum_filter_not, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The terms below the anti-diagonal are nonnegative. -/
lemma tail_term_nonneg {n : ℕ} {h : ℕ → ℝ} (hB : Admissible n h) :
    ∀ p ∈ (range n ×ˢ range n).filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < n),
      0 ≤ h (p.1 + p.2) * (x p.1 * x p.2) := by
  intro p hp
  simp only [mem_filter, mem_product, mem_range] at hp
  exact mul_nonneg (hB.tail_nonneg _ (by omega) (by omega))
    (mul_nonneg (x_nonneg _) (x_nonneg _))

/-- `‖Bx - x‖² ≤ 2 (‖x‖² - ⟨x, Bx⟩)` for a contraction `B`. -/
lemma sum_sub_sq_le {n : ℕ} {h : ℕ → ℝ} (hB : Admissible n h) :
    ∑ i ∈ range n, ((∑ j ∈ range n, h (i + j) * x j) - x i) ^ 2
      ≤ 2 * (landau n - ∑ i ∈ range n, x i * ∑ j ∈ range n, h (i + j) * x j) := by
  have hsq := sum_sq_le_of_specNorm_le_one hB.norm_le x
  have hexp : ∑ i ∈ range n, ((∑ j ∈ range n, h (i + j) * x j) - x i) ^ 2
      = ∑ i ∈ range n, (∑ j ∈ range n, h (i + j) * x j) ^ 2
        - 2 * (∑ i ∈ range n, x i * ∑ j ∈ range n, h (i + j) * x j)
        + ∑ i ∈ range n, x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, landau]
  linarith

/-! ### The extremal property -/

/-- **The extremal property, bound** (paper Proposition `prop:extremal`): a real
Hankel matrix of spectral norm at most `1`, with nonnegative entries below the
anti-diagonal, has first-row sum at most Landau's constant. -/
theorem sum_profile_le {n : ℕ} {h : ℕ → ℝ} (hB : Admissible n h) :
    ∑ k ∈ range n, h k ≤ ∑ m ∈ range n, x m ^ 2 := by
  have h1 := sum_sub_sq_le hB
  have h2 : 0 ≤ ∑ i ∈ range n, ((∑ j ∈ range n, h (i + j) * x j) - x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 := Finset.sum_nonneg (tail_term_nonneg hB)
  have h4 := form_eq n h
  rw [landau] at h1
  linarith

/-- If the bound is attained, the entries below the anti-diagonal vanish. -/
lemma tail_eq_zero {n : ℕ} {h : ℕ → ℝ} (hB : Admissible n h)
    (heq : ∑ k ∈ range n, h k = landau n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : n ≤ i + j) : h (i + j) = 0 := by
  have h1 := sum_sub_sq_le hB
  have h2 : 0 ≤ ∑ i ∈ range n, ((∑ j ∈ range n, h (i + j) * x j) - x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 := Finset.sum_nonneg (tail_term_nonneg hB)
  have h4 := form_eq n h
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (tail_term_nonneg hB)).mp
    (by linarith) (i, j) (by simp [hi, hj, hij])
  simpa [(x_pos i).ne', (x_pos j).ne'] using h5

/-- If the bound is attained, `x` is a fixed vector of `B`. -/
lemma fixed_of_eq {n : ℕ} {h : ℕ → ℝ} (hB : Admissible n h)
    (heq : ∑ k ∈ range n, h k = landau n) {i : ℕ} (hi : i < n) :
    ∑ j ∈ range n, h (i + j) * x j = x i := by
  have h1 := sum_sub_sq_le hB
  have h2 : 0 ≤ ∑ i ∈ range n, ((∑ j ∈ range n, h (i + j) * x j) - x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 := Finset.sum_nonneg (tail_term_nonneg hB)
  have h4 := form_eq n h
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp
    (show ∑ i ∈ range n, ((∑ j ∈ range n, h (i + j) * x j) - x i) ^ 2 = 0 by linarith)
    i (mem_range.mpr hi)
  linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h5]

/-- The equation `Bx = x` is triangular, so it determines the profile on and
above the anti-diagonal. -/
lemma profile_eq {n : ℕ} {h : ℕ → ℝ}
    (htail : ∀ i j, i < n → j < n → n ≤ i + j → h (i + j) = 0)
    (hfix : ∀ i, i < n → ∑ j ∈ range n, h (i + j) * x j = x i) :
    ∀ k, k < n → h k = majorantProfile n k := by
  suffices H : ∀ m k, k < n → n - k = m → h k = majorantProfile n k from
    fun k hk => H _ k hk rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk hm
    have hdiff : ∑ j ∈ range n, (h (k + j) - majorantProfile n (k + j)) * x j = 0 := by
      have h1 := hfix k hk
      have h2 := eig n k hk
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [h1]
      simp only [M] at h2
      simp only [majorantProfile]
      rw [h2, sub_self]
    have hsingle : ∑ j ∈ range n, (h (k + j) - majorantProfile n (k + j)) * x j
        = (h (k + 0) - majorantProfile n (k + 0)) * x 0 := by
      refine Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) fun j hj hj0 => ?_
      rw [mem_range] at hj
      rcases lt_or_ge (k + j) n with hkj | hkj
      · rw [ih (n - (k + j)) (by omega) (k + j) hkj rfl, sub_self, zero_mul]
      · rw [htail k j hk hj hkj, majorantProfile, A_eq_zero hkj, A_eq_zero (by omega),
          sub_zero, sub_zero, zero_mul]
    rw [hsingle, x_zero, mul_one, add_zero] at hdiff
    linarith

/-- **The extremal property, uniqueness** (paper Proposition `prop:extremal`):
equality holds if and only if `B = M n`. -/
theorem sum_profile_eq_iff {n : ℕ} {h : ℕ → ℝ} (hB : Admissible n h) :
    ∑ k ∈ range n, h k = ∑ m ∈ range n, x m ^ 2 ↔ hankel n h = majorant n := by
  constructor
  · intro heq
    have htail : ∀ i j, i < n → j < n → n ≤ i + j → h (i + j) = 0 :=
      fun i j hi hj hij => tail_eq_zero hB heq hi hj hij
    have hprof := profile_eq htail fun i hi => fixed_of_eq hB heq hi
    ext i j
    change h (i + j) = M n i j
    rcases lt_or_ge ((i : ℕ) + j) n with hij | hij
    · exact hprof _ hij
    · rw [htail i j i.isLt j.isLt hij, M_eq_zero hij]
  · intro heq
    have hk : ∀ k ∈ range n, h k = majorantProfile n k := by
      intro k hk
      have hkn : k < n := mem_range.mp hk
      have := congrFun (congrFun heq ⟨0, by omega⟩) ⟨k, hkn⟩
      simpa [hankel, majorant, M, majorantProfile] using this
    rw [Finset.sum_congr rfl hk, sum_majorantProfile, landau]

/-- Landau's constant is the greatest first-row sum, and `M n` attains it. -/
theorem isGreatest_landau (n : ℕ) :
    IsGreatest {s : ℝ | ∃ h : ℕ → ℝ, Admissible n h ∧ s = ∑ k ∈ range n, h k}
      (∑ m ∈ range n, x m ^ 2) := by
  refine ⟨⟨majorantProfile n, majorant_admissible n, ?_⟩, ?_⟩
  · rw [sum_majorantProfile, landau]
  · rintro s ⟨h, hB, rfl⟩
    exact sum_profile_le hB

/-- The sign condition cannot be dropped: for `n = 2` the orthogonal Hankel
matrix with rows `(1, 1) / √2` and `(1, -1) / √2` has first-row sum `√2`, above
Landau's constant `5/4`. -/
theorem exists_neg_tail :
    ∃ h : ℕ → ℝ, specNorm (hankel 2 h) ≤ 1 ∧
      ∑ k ∈ range 2, h k = Real.sqrt 2 ∧ ∑ m ∈ range 2, x m ^ 2 < Real.sqrt 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun k => if k = 2 then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2, ?_, ?_, ?_⟩
  · refine specNorm_le_one_of_sum_sq_le fun v => le_of_eq ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    linear_combination ((v 0 ^ 2 + v 1 ^ 2) / 2) * hs
  · simp [Finset.sum_range_succ]
  · have h1 : ∑ m ∈ range 2, x m ^ 2 = 5 / 4 := by
      norm_num [Finset.sum_range_succ, x, Nat.centralBinom, Nat.choose]
    rw [h1]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

end HilbertPi
