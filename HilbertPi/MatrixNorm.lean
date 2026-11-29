/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.SchurTest
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The norm of a possibly infinite matrix, and the two lemmas of paper Section 2

A matrix is a function `A : ι → ι → ℝ`. The index type `ι` is arbitrary; the
paper uses `{0, …, n-1}` and `ℕ`. Its norm is the supremum of `⟨u, A v⟩` over
finitely supported unit vectors, as an extended real number:

* `matNorm` — the norm;
* `matNorm_mono` — paper Lemma 1 (domination);
* `matNorm_le_of_subeigenvector`, `matNorm_eq_of_eigenvector` — paper Lemma 2
  (eigenvector bound): the inequality, and the equality with attainment;
* `matNorm_eq_sSup_l2` — for a bounded matrix the supremum over all unit vectors
  of `ℓ²` is the same; `l2Form_le` contains the convergence this needs.
-/

namespace HilbertPi

open Finset

variable {ι : Type*}

/-! ### Definitions -/

/-- `⟨u, A v⟩` for finitely supported vectors. -/
noncomputable def pairing (A : ι → ι → ℝ) (u v : ι →₀ ℝ) : ℝ :=
  ∑ i ∈ u.support, ∑ j ∈ v.support, u i * A i j * v j

/-- `‖u‖²` for a finitely supported vector. -/
noncomputable def normSq (u : ι →₀ ℝ) : ℝ := ∑ i ∈ u.support, u i ^ 2

/-- **The norm of a possibly infinite matrix** (paper Section 2): the supremum
of `⟨u, A v⟩` over finitely supported vectors with `‖u‖ = ‖v‖ = 1`. -/
noncomputable def matNorm (A : ι → ι → ℝ) : EReal :=
  sSup {c : EReal | ∃ u v : ι →₀ ℝ, normSq u = 1 ∧ normSq v = 1 ∧ c = (pairing A u v : ℝ)}

/-- `⟨u, A v⟩ = ∑ i, u i * ∑ j, A i j * v j` for infinite vectors. -/
noncomputable def l2Form (A : ι → ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑' i, u i * ∑' j, A i j * v j

/-- A unit vector of `ℓ²`. -/
def IsUnitL2 (u : ι → ℝ) : Prop := Summable (fun i => u i ^ 2) ∧ ∑' i, u i ^ 2 = 1

/-- The norm of `A` is attained at the `ℓ²` unit vector `w`. -/
def IsAttainedAt (A : ι → ι → ℝ) (w : ι → ℝ) : Prop :=
  IsUnitL2 w ∧ ((l2Form A w w : ℝ) : EReal) = matNorm A

/-! ### Finitely supported vectors -/

lemma pairing_eq_sum {A : ι → ι → ℝ} {u v : ι →₀ ℝ} {s t : Finset ι}
    (hs : u.support ⊆ s) (ht : v.support ⊆ t) :
    pairing A u v = ∑ i ∈ s, ∑ j ∈ t, u i * A i j * v j := by
  rw [pairing, Finset.sum_subset hs fun i _ hi => by
    simp [Finsupp.notMem_support_iff.mp hi]]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_subset ht fun j _ hj => by
    simp [Finsupp.notMem_support_iff.mp hj]

lemma normSq_eq_sum {u : ι →₀ ℝ} {s : Finset ι} (hs : u.support ⊆ s) :
    normSq u = ∑ i ∈ s, u i ^ 2 :=
  Finset.sum_subset hs fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]

lemma normSq_nonneg (u : ι →₀ ℝ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma eq_zero_of_normSq_eq_zero {u : ι →₀ ℝ} (h : normSq u = 0) : u = 0 := by
  ext i
  by_cases hi : i ∈ u.support
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h i hi
    simpa using this
  · exact Finsupp.notMem_support_iff.mp hi

lemma normSq_smul (c : ℝ) (u : ι →₀ ℝ) : normSq (c • u) = c ^ 2 * normSq u := by
  rw [normSq_eq_sum (s := u.support) Finsupp.support_smul, normSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_pow]

lemma pairing_smul (A : ι → ι → ℝ) (c d : ℝ) (u v : ι →₀ ℝ) :
    pairing A (c • u) (d • v) = c * d * pairing A u v := by
  rw [pairing_eq_sum (s := u.support) (t := v.support) Finsupp.support_smul
    Finsupp.support_smul, pairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

lemma pairing_le_matNorm (A : ι → ι → ℝ) {u v : ι →₀ ℝ} (hu : normSq u = 1)
    (hv : normSq v = 1) : ((pairing A u v : ℝ) : EReal) ≤ matNorm A :=
  le_sSup ⟨u, v, hu, hv, rfl⟩

lemma matNorm_le {A : ι → ι → ℝ} {C : EReal}
    (h : ∀ u v : ι →₀ ℝ, normSq u = 1 → normSq v = 1 → ((pairing A u v : ℝ) : EReal) ≤ C) :
    matNorm A ≤ C := by
  refine sSup_le ?_
  rintro _ ⟨u, v, hu, hv, rfl⟩
  exact h u v hu hv

/-- A bound on the norm bounds the form on all finitely supported vectors. -/
lemma pairing_le {A : ι → ι → ℝ} {C : ℝ} (hC : matNorm A ≤ (C : EReal)) (u v : ι →₀ ℝ) :
    pairing A u v ≤ C * Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
  rcases (normSq_nonneg u).eq_or_lt with hu | hu
  · simp [eq_zero_of_normSq_eq_zero hu.symm, pairing, normSq]
  rcases (normSq_nonneg v).eq_or_lt with hv | hv
  · simp [eq_zero_of_normSq_eq_zero hv.symm, pairing, normSq]
  set a := Real.sqrt (normSq u) with ha
  set b := Real.sqrt (normSq v) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr hu
  have hb0 : 0 < b := Real.sqrt_pos.mpr hv
  have hu1 : normSq (a⁻¹ • u) = 1 := by
    rw [normSq_smul, ← Real.sq_sqrt hu.le, ← ha]
    field_simp
  have hv1 : normSq (b⁻¹ • v) = 1 := by
    rw [normSq_smul, ← Real.sq_sqrt hv.le, ← hb]
    field_simp
  have h := EReal.coe_le_coe_iff.mp ((pairing_le_matNorm A hu1 hv1).trans hC)
  rw [pairing_smul] at h
  calc pairing A u v = (a⁻¹ * b⁻¹ * pairing A u v) * (a * b) := by field_simp
    _ ≤ C * (a * b) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = C * a * b := by ring

/-- The same for arbitrary vectors restricted to finite sets. -/
lemma sum_sum_le {A : ι → ι → ℝ} {C : ℝ} (hC : matNorm A ≤ (C : EReal)) (s t : Finset ι)
    (u v : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, u i * A i j * v j
      ≤ C * Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ j ∈ t, v j ^ 2) := by
  classical
  set u' : ι →₀ ℝ := Finsupp.indicator s fun i _ => u i with hu'
  set v' : ι →₀ ℝ := Finsupp.indicator t fun i _ => v i with hv'
  have hsu : u'.support ⊆ s := Finsupp.support_indicator_subset _ _
  have hsv : v'.support ⊆ t := Finsupp.support_indicator_subset _ _
  have hu : ∀ i ∈ s, u' i = u i := fun i hi => by simp [hu', Finsupp.indicator_apply, hi]
  have hv : ∀ i ∈ t, v' i = v i := fun i hi => by simp [hv', Finsupp.indicator_apply, hi]
  have h := pairing_le hC u' v'
  rw [pairing_eq_sum hsu hsv, normSq_eq_sum hsu, normSq_eq_sum hsv] at h
  have h1 : ∑ i ∈ s, ∑ j ∈ t, u' i * A i j * v' j = ∑ i ∈ s, ∑ j ∈ t, u i * A i j * v j :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [hu i hi, hv j hj]
  have h2 : ∑ i ∈ s, u' i ^ 2 = ∑ i ∈ s, u i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [hu i hi]
  have h3 : ∑ j ∈ t, v' j ^ 2 = ∑ j ∈ t, v j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [hv j hj]
  rwa [h1, h2, h3] at h

/-! ### Paper Lemma 1 -/

/-- The entrywise absolute value of a finitely supported vector. -/
noncomputable def absVec (u : ι →₀ ℝ) : ι →₀ ℝ := u.mapRange (fun a => |a|) abs_zero

lemma absVec_apply (u : ι →₀ ℝ) (i : ι) : absVec u i = |u i| := rfl

lemma absVec_support (u : ι →₀ ℝ) : (absVec u).support ⊆ u.support :=
  Finsupp.support_mapRange

lemma normSq_absVec (u : ι →₀ ℝ) : normSq (absVec u) = normSq u := by
  rw [normSq_eq_sum (absVec_support u), normSq]
  exact Finset.sum_congr rfl fun i _ => by rw [absVec_apply, sq_abs]

/-- **Domination** (paper Lemma 1): if `0 ≤ A ≤ B` entrywise, then `‖A‖ ≤ ‖B‖`. -/
theorem matNorm_mono {A B : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    matNorm A ≤ matNorm B := by
  refine matNorm_le fun u v hu hv => ?_
  refine le_trans ?_ (pairing_le_matNorm B (u := absVec u) (v := absVec v)
    (by rw [normSq_absVec, hu]) (by rw [normSq_absVec, hv]))
  rw [EReal.coe_le_coe_iff, pairing_eq_sum (absVec_support u) (absVec_support v), pairing]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [absVec_apply, absVec_apply]
  calc u i * A i j * v j ≤ |u i * A i j * v j| := le_abs_self _
    _ = |u i| * A i j * |v j| := by rw [abs_mul, abs_mul, abs_of_nonneg (hA i j)]
    _ ≤ |u i| * B i j * |v j| := by gcongr; exact hAB i j

/-! ### Paper Lemma 2, the inequality -/

/-- The weighted row sums in the Schur test, for a subeigenvector `x`. -/
lemma sum_weighted_le {B : ι → ι → ℝ} {x : ι → ℝ} {θ : ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hx : ∀ i, 0 < x i)
    (hsum : ∀ i, Summable fun j => B i j * x j)
    (hrow : ∀ i, ∑' j, B i j * x j ≤ θ * x i) (s t : Finset ι) (u : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, B i j * (x j / x i * u i ^ 2) ≤ θ * ∑ i ∈ s, u i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpart : ∑ j ∈ t, B i j * x j ≤ θ * x i :=
    ((hsum i).sum_le_tsum t fun j _ => mul_nonneg (hB i j) (hx j).le).trans (hrow i)
  have h1 : ∑ j ∈ t, B i j * (x j / x i * u i ^ 2)
      = (u i ^ 2 / x i) * ∑ j ∈ t, B i j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  calc (u i ^ 2 / x i) * ∑ j ∈ t, B i j * x j
      ≤ (u i ^ 2 / x i) * (θ * x i) :=
        mul_le_mul_of_nonneg_left hpart (div_nonneg (sq_nonneg _) (hx i).le)
    _ = θ * u i ^ 2 := by
        have := (hx i).ne'
        field_simp

/-- **Eigenvector bound** (paper Lemma 2, first statement): if `B` is symmetric
with nonnegative entries and `∑ j, B i j * x j ≤ θ * x i` for a positive vector
`x`, then `‖B‖ ≤ θ`. -/
theorem matNorm_le_of_subeigenvector {B : ι → ι → ℝ} {x : ι → ℝ} {θ : ℝ}
    (hsymm : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j) (hx : ∀ i, 0 < x i)
    (hsum : ∀ i, Summable fun j => B i j * x j)
    (hrow : ∀ i, ∑' j, B i j * x j ≤ θ * x i) :
    matNorm B ≤ (θ : EReal) := by
  have hside := sum_weighted_le hB hx hsum hrow
  refine matNorm_le fun u v hu hv => ?_
  rw [EReal.coe_le_coe_iff]
  have hterm : ∀ i j, u i * B i j * v j
      ≤ 1 / 2 * (B i j * (x j / x i * u i ^ 2)) + 1 / 2 * (B j i * (x i / x j * v j ^ 2)) := by
    intro i j
    have h1 : u i * B i j * v j ≤ B i j * (|u i| * |v j|) := by
      calc u i * B i j * v j = B i j * (u i * v j) := by ring
        _ ≤ B i j * |u i * v j| := mul_le_mul_of_nonneg_left (le_abs_self _) (hB i j)
        _ = B i j * (|u i| * |v j|) := by rw [abs_mul]
    have h2 := mul_le_mul_of_nonneg_left
      (abs_mul_abs_le_weighted (hx j) (hx i) (u i) (v j)) (hB i j)
    rw [hsymm j i]
    linarith
  calc pairing B u v
      ≤ ∑ i ∈ u.support, ∑ j ∈ v.support,
          (1 / 2 * (B i j * (x j / x i * u i ^ 2)) + 1 / 2 * (B j i * (x i / x j * v j ^ 2))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 1 / 2 * (∑ i ∈ u.support, ∑ j ∈ v.support, B i j * (x j / x i * u i ^ 2))
        + 1 / 2 * (∑ j ∈ v.support, ∑ i ∈ u.support, B j i * (x i / x j * v j ^ 2)) := by
        rw [Finset.sum_comm (s := v.support)]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 1 / 2 * (θ * normSq u) + 1 / 2 * (θ * normSq v) := by
        have h1 := hside u.support v.support u
        have h2 := hside v.support u.support v
        rw [normSq, normSq]
        linarith
    _ = θ := by rw [hu, hv]; ring

/-! ### The norm and `ℓ²` -/

/-- A real bound on the norm is nonnegative. -/
lemma bound_nonneg [Nonempty ι] {A : ι → ι → ℝ} {C : ℝ} (hC : matNorm A ≤ (C : EReal)) :
    0 ≤ C := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := sum_sum_le hC {i} {i} (fun _ => 1) (fun _ => 1)
  have h2 := sum_sum_le hC {i} {i} (fun _ => 1) (fun _ => -1)
  simp at h1 h2
  linarith

/-- Column sums against a finitely supported vector are square-summable. -/
lemma sum_col_sq_le {A : ι → ι → ℝ} {C : ℝ} (hC : matNorm A ≤ (C : EReal))
    (s t : Finset ι) (u : ι → ℝ) :
    ∑ j ∈ t, (∑ i ∈ s, u i * A i j) ^ 2 ≤ C ^ 2 * ∑ i ∈ s, u i ^ 2 := by
  set c : ι → ℝ := fun j => ∑ i ∈ s, u i * A i j with hc
  set a := ∑ j ∈ t, c j ^ 2 with ha
  set b := ∑ i ∈ s, u i ^ 2 with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := sum_sum_le hC s t u c
  have hform : ∑ i ∈ s, ∑ j ∈ t, u i * A i j * c j = a := by
    rw [Finset.sum_comm, ha]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sq]
  rw [hform] at h
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (sq_nonneg C) hb0
  · have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr hpos
    have h2 : Real.sqrt a ≤ C * Real.sqrt b := by
      refine le_of_mul_le_mul_right ?_ hs
      rwa [Real.mul_self_sqrt ha0]
    calc a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha0).symm
      _ ≤ (C * Real.sqrt b) ^ 2 := pow_le_pow_left₀ hs.le h2 2
      _ = C ^ 2 * b := by rw [mul_pow, Real.sq_sqrt hb0]

/-- The product of two square-summable families is summable. -/
lemma summable_mul_of_sq {f g : ι → ℝ} (hf : Summable fun i => f i ^ 2)
    (hg : Summable fun i => g i ^ 2) : Summable fun i => f i * g i := by
  refine Summable.of_norm_bounded (hf.add hg) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f i| - |g i|), sq_abs (f i), sq_abs (g i), abs_nonneg (f i),
    abs_nonneg (g i), mul_nonneg (abs_nonneg (f i)) (abs_nonneg (g i))]

lemma summable_col {A : ι → ι → ℝ} {C : ℝ} (hC : matNorm A ≤ (C : EReal))
    (s : Finset ι) (u : ι → ℝ) {v : ι → ℝ} (hv : Summable fun j => v j ^ 2) :
    Summable fun j => (∑ i ∈ s, u i * A i j) * v j :=
  summable_mul_of_sq (summable_of_sum_le (fun _ => sq_nonneg _)
    fun t => sum_col_sq_le hC s t u) hv

/-- Each row of a bounded matrix is summable against a vector of `ℓ²`. -/
lemma summable_row {A : ι → ι → ℝ} {C : ℝ} (hC : matNorm A ≤ (C : EReal))
    {v : ι → ℝ} (hv : Summable fun j => v j ^ 2) (i : ι) : Summable fun j => A i j * v j := by
  simpa using summable_col hC {i} (fun _ => 1) hv

lemma sum_mul_tsum_le {A : ι → ι → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : matNorm A ≤ (C : EReal))
    {v : ι → ℝ} (hv : Summable fun j => v j ^ 2) (s : Finset ι) (u : ι → ℝ) :
    ∑ i ∈ s, u i * ∑' j, A i j * v j
      ≤ C * Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑' j, v j ^ 2) := by
  have h1 : ∑ i ∈ s, u i * ∑' j, A i j * v j = ∑' j, (∑ i ∈ s, u i * A i j) * v j := by
    have h2 : ∀ i ∈ s, Summable fun j => u i * (A i j * v j) := fun i _ =>
      (summable_row hC hv i).mul_left (u i)
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum h2]
    refine tsum_congr fun j => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  refine (summable_col hC s u hv).tsum_le_of_sum_le fun t => ?_
  have h3 := sum_sum_le hC s t u v
  rw [Finset.sum_comm] at h3
  simp only [← Finset.sum_mul] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (mul_nonneg hC0 (Real.sqrt_nonneg _)))
  exact hv.sum_le_tsum t fun _ _ => sq_nonneg _

/-- For a bounded matrix and vectors of `ℓ²`, the series defining `⟨u, A v⟩`
converges absolutely. -/
lemma summable_l2Form {A : ι → ι → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : matNorm A ≤ (C : EReal))
    {u v : ι → ℝ} (hu : Summable fun i => u i ^ 2) (hv : Summable fun j => v j ^ 2) :
    Summable fun i => u i * ∑' j, A i j * v j := by
  refine Summable.of_abs (summable_of_sum_le
    (c := C * Real.sqrt (∑' i, u i ^ 2) * Real.sqrt (∑' j, v j ^ 2)) (fun _ => abs_nonneg _)
    fun s => ?_)
  set y : ι → ℝ := fun i => ∑' j, A i j * v j with hy
  set w : ι → ℝ := fun i => if 0 ≤ u i * y i then u i else -u i with hw
  have hw1 : ∀ i, |u i * y i| = w i * y i := by
    intro i
    by_cases h : 0 ≤ u i * y i
    · simp [hw, h, abs_of_nonneg h]
    · simp [hw, h, abs_of_neg (not_le.mp h)]
  have hw2 : ∀ i, w i ^ 2 = u i ^ 2 := by
    intro i
    by_cases h : 0 ≤ u i * y i <;> simp [hw, h]
  rw [Finset.sum_congr rfl fun i _ => hw1 i]
  refine (sum_mul_tsum_le hC0 hC hv s w).trans ?_
  rw [Finset.sum_congr rfl fun i _ => hw2 i]
  have h1 : Real.sqrt (∑ i ∈ s, u i ^ 2) ≤ Real.sqrt (∑' i, u i ^ 2) :=
    Real.sqrt_le_sqrt (hu.sum_le_tsum s fun _ _ => sq_nonneg _)
  have h2 := Real.sqrt_nonneg (∑' j, v j ^ 2)
  gcongr

/-- **The form on `ℓ²`**: a bound on finitely supported vectors extends to `ℓ²`. -/
theorem l2Form_le {A : ι → ι → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : matNorm A ≤ (C : EReal))
    {u v : ι → ℝ} (hu : Summable fun i => u i ^ 2) (hv : Summable fun j => v j ^ 2) :
    l2Form A u v ≤ C * Real.sqrt (∑' i, u i ^ 2) * Real.sqrt (∑' j, v j ^ 2) := by
  refine (summable_l2Form hC0 hC hu hv).tsum_le_of_sum_le fun s => ?_
  refine (sum_mul_tsum_le hC0 hC hv s u).trans ?_
  have h1 : Real.sqrt (∑ i ∈ s, u i ^ 2) ≤ Real.sqrt (∑' i, u i ^ 2) :=
    Real.sqrt_le_sqrt (hu.sum_le_tsum s fun _ _ => sq_nonneg _)
  have h2 := Real.sqrt_nonneg (∑' j, v j ^ 2)
  gcongr

lemma l2Form_coe (A : ι → ι → ℝ) (u v : ι →₀ ℝ) : l2Form A u v = pairing A u v := by
  rw [l2Form, pairing, tsum_eq_sum (s := u.support) fun i hi => by
    simp [Finsupp.notMem_support_iff.mp hi]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_sum (s := v.support) fun j hj => by
    simp [Finsupp.notMem_support_iff.mp hj], Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma isUnitL2_coe {u : ι →₀ ℝ} (hu : normSq u = 1) : IsUnitL2 (u : ι → ℝ) := by
  have h0 : ∀ i ∉ u.support, u i ^ 2 = 0 := fun i hi => by
    simp [Finsupp.notMem_support_iff.mp hi]
  exact ⟨summable_of_ne_finset_zero (s := u.support) fun i hi => h0 i hi,
    by rw [tsum_eq_sum (s := u.support) fun i hi => h0 i hi]; exact hu⟩

lemma IsUnitL2.nonempty {u : ι → ℝ} (hu : IsUnitL2 u) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hu.2
  simp at this

/-- The form at unit vectors of `ℓ²` is at most the norm. -/
lemma l2Form_le_matNorm {A : ι → ι → ℝ} {u v : ι → ℝ} (hu : IsUnitL2 u) (hv : IsUnitL2 v) :
    ((l2Form A u v : ℝ) : EReal) ≤ matNorm A := by
  have := hu.nonempty
  refine EReal.le_of_forall_lt_iff_le.mp fun D hD => ?_
  have h := l2Form_le (bound_nonneg hD.le) hD.le hu.1 hv.1
  rw [hu.2, hv.2, Real.sqrt_one, mul_one, mul_one] at h
  exact EReal.coe_le_coe_iff.mpr h

/-- **The norm on `ℓ²`** (paper Section 2): the supremum over all unit vectors of
`ℓ²` equals the supremum over finitely supported ones. When the norm is finite,
every series in `l2Form` converges absolutely (`summable_row`, `summable_l2Form`). -/
theorem matNorm_eq_sSup_l2 (A : ι → ι → ℝ) :
    matNorm A = sSup {c : EReal | ∃ u v : ι → ℝ, IsUnitL2 u ∧ IsUnitL2 v ∧
      c = (l2Form A u v : ℝ)} := by
  refine le_antisymm (matNorm_le fun u v hu hv => ?_) (sSup_le ?_)
  · exact le_sSup ⟨u, v, isUnitL2_coe hu, isUnitL2_coe hv, by rw [l2Form_coe]⟩
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    exact l2Form_le_matNorm hu hv

/-! ### Paper Lemma 2, equality and attainment -/

/-- **Eigenvector bound** (paper Lemma 2, second statement): if moreover
`∑ j, B i j * x j = θ * x i` for every `i` and `x` is square-summable, then
`‖B‖ = θ`, and the norm is attained at `x / ‖x‖`. -/
theorem matNorm_eq_of_eigenvector [Nonempty ι] {B : ι → ι → ℝ} {x : ι → ℝ} {θ : ℝ}
    (hsymm : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 ≤ B i j) (hx : ∀ i, 0 < x i)
    (hsum : ∀ i, Summable fun j => B i j * x j)
    (hrow : ∀ i, ∑' j, B i j * x j = θ * x i) (hx2 : Summable fun i => x i ^ 2) :
    matNorm B = (θ : EReal) ∧
      IsAttainedAt B (fun i => x i / Real.sqrt (∑' k, x k ^ 2)) := by
  have hle : matNorm B ≤ (θ : EReal) :=
    matNorm_le_of_subeigenvector hsymm hB hx hsum fun i => (hrow i).le
  set S := ∑' k, x k ^ 2 with hS
  have hSpos : 0 < S := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact hx2.tsum_pos (fun _ => sq_nonneg _) i (pow_pos (hx i) 2)
  have hunit : IsUnitL2 fun i => x i / Real.sqrt S := by
    have h1 : ∀ i, (x i / Real.sqrt S) ^ 2 = x i ^ 2 / S := fun i => by
      rw [div_pow, Real.sq_sqrt hSpos.le]
    refine ⟨by simpa only [h1] using hx2.div_const S, ?_⟩
    simp only [h1]
    rw [tsum_div_const, ← hS, div_self hSpos.ne']
  have hform : l2Form B (fun i => x i / Real.sqrt S) (fun i => x i / Real.sqrt S) = θ := by
    have h1 : ∀ i, ∑' j, B i j * (x j / Real.sqrt S) = θ * x i / Real.sqrt S := fun i => by
      simp only [← mul_div_assoc]
      rw [tsum_div_const, hrow i]
    have h2 : ∀ i, x i / Real.sqrt S * ∑' j, B i j * (x j / Real.sqrt S)
        = θ * (x i ^ 2 / S) := fun i => by
      rw [h1 i]
      calc x i / Real.sqrt S * (θ * x i / Real.sqrt S)
          = θ * (x i ^ 2 / (Real.sqrt S * Real.sqrt S)) := by ring
        _ = θ * (x i ^ 2 / S) := by rw [Real.mul_self_sqrt hSpos.le]
    rw [l2Form]
    simp only [h2]
    rw [tsum_mul_left, tsum_div_const, ← hS, div_self hSpos.ne', mul_one]
  have hge : (θ : EReal) ≤ matNorm B := by
    have := l2Form_le_matNorm (A := B) hunit hunit
    rwa [hform] at this
  have heq := le_antisymm hle hge
  exact ⟨heq, hunit, by rw [hform, heq]⟩

end HilbertPi
