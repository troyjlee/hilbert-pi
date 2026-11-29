/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.WarmUp

/-!
# The norm of `H_λ` is attained if and only if `λ < 1/2` (paper Section 5)

Equality in the eigenvector bound (paper Lemma 2) forces both vectors to be
multiples of the positive subeigenvector, when all entries are positive. For
`λ ≥ 1/2` the sequence `x` of the warm-up is a subeigenvector of `H_λ` with
constant `π`, and it is not square-summable.

* `eq_mul_of_le_l2Form` — equality in the eigenvector bound;
* `l2Form_lt_of_not_summable` — if `x` is not square-summable, the bound is strict
  at every pair of unit vectors of `ℓ²`;
* `l2Form_hilbert_lt_pi` — `⟨u, H_λ v⟩ < π` for `λ ≥ 1/2` and unit vectors
  `u, v ∈ ℓ²`;
* `hilbert_attained_iff`, `hilbert_attainedAt_iff` — the norm of `H_λ` is attained
  if and only if `λ < 1/2`;
* `matNorm_hilbert_eq_csc` — with `matNorm_hilbert_eq_pi`, the value of the norm for
  every `λ > 0`;
* `hilbert_inequality_l2_strict` — the same in Mathlib's `ℓ²`: Hilbert's inequality
  is strict unless `f = 0` or `g = 0`.
-/

namespace HilbertPi

open Finset Filter Topology
open scoped Real ENNReal

section General

variable {ι : Type*}

/-- **Equality in the eigenvector bound**: let `B` be symmetric with positive
entries and `∑ j, B i j * x j ≤ θ * x i` for a positive vector `x`. If
`⟨u, B v⟩ ≥ θ` for unit vectors `u, v` of `ℓ²`, then `u` and `v` are the same
multiple of `x`. -/
theorem eq_mul_of_le_l2Form {B : ι → ι → ℝ} {x : ι → ℝ} {θ : ℝ}
    (hsymm : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 < B i j) (hx : ∀ i, 0 < x i)
    (hsum : ∀ i, Summable fun j => B i j * x j)
    (hrow : ∀ i, ∑' j, B i j * x j ≤ θ * x i)
    {u v : ι → ℝ} (hu : IsUnitL2 u) (hv : IsUnitL2 v) (h : θ ≤ l2Form B u v) :
    ∃ c : ℝ, ∀ i, u i = c * x i ∧ v i = c * x i := by
  classical
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => (hB i j).le
  have hC : matNorm B ≤ (θ : EReal) := matNorm_le_of_subeigenvector hsymm hB0 hx hsum hrow
  have hne := hu.nonempty
  have hθ : 0 ≤ θ := bound_nonneg hC
  set D : ι → ι → ℝ := fun i j => B i j * (x i * x j) * (u i / x i - v j / x j) ^ 2 with hD
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j =>
    mul_nonneg (mul_nonneg (hB0 i j) (mul_nonneg (hx i).le (hx j).le)) (sq_nonneg _)
  -- the defect in the Schur test, on finite sets
  have hfin : ∀ (a b : ι) (s t : Finset ι), a ∈ s → b ∈ t →
      ∑ i ∈ s, ∑ j ∈ t, u i * B i j * v j ≤ θ - D a b / 2 := by
    intro a b s t ha hb
    have h1 : D a b ≤ ∑ i ∈ s, ∑ j ∈ t, D i j :=
      (Finset.single_le_sum (f := fun j => D a j) (fun j _ => hD0 a j) hb).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ t, D i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hD0 i j) ha)
    have h2 : ∀ i j, D i j = B i j * (x j / x i * u i ^ 2) + B j i * (x i / x j * v j ^ 2)
        - 2 * (u i * B i j * v j) := by
      intro i j
      have hi := (hx i).ne'
      have hj := (hx j).ne'
      rw [hD, hsymm j i]
      field_simp
      ring
    have h3 : ∑ i ∈ s, ∑ j ∈ t, D i j
        = (∑ i ∈ s, ∑ j ∈ t, B i j * (x j / x i * u i ^ 2))
          + (∑ j ∈ t, ∑ i ∈ s, B j i * (x i / x j * v j ^ 2))
          - 2 * ∑ i ∈ s, ∑ j ∈ t, u i * B i j * v j := by
      rw [Finset.sum_comm (s := t)]
      simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h4 := sum_weighted_le hB0 hx hsum hrow s t u
    have h5 := sum_weighted_le hB0 hx hsum hrow t s v
    have h6 : ∑ i ∈ s, u i ^ 2 ≤ 1 := hu.2 ▸ hu.1.sum_le_tsum s fun _ _ => sq_nonneg _
    have h7 : ∑ j ∈ t, v j ^ 2 ≤ 1 := hv.2 ▸ hv.1.sum_le_tsum t fun _ _ => sq_nonneg _
    have h8 := mul_le_mul_of_nonneg_left h6 hθ
    have h9 := mul_le_mul_of_nonneg_left h7 hθ
    linarith
  -- the same for the infinite form
  have hinf : ∀ a b : ι, l2Form B u v ≤ θ - D a b / 2 := by
    intro a b
    have hrowlim : ∀ s : Finset ι, a ∈ s →
        ∑ i ∈ s, u i * ∑' j, B i j * v j ≤ θ - D a b / 2 := by
      intro s ha
      have hs : HasSum (fun j => ∑ i ∈ s, u i * (B i j * v j))
          (∑ i ∈ s, u i * ∑' j, B i j * v j) :=
        hasSum_sum fun i _ => (summable_row hC hv.1 i).hasSum.mul_left (u i)
      refine le_of_tendsto hs ?_
      simp only [SummationFilter.unconditional_filter]
      filter_upwards [eventually_ge_atTop ({b} : Finset ι)] with t ht
      have hb : b ∈ t := ht (Finset.mem_singleton_self b)
      refine le_trans (le_of_eq ?_) (hfin a b s t ha hb)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine le_of_tendsto (summable_l2Form hθ hC hu.1 hv.1).hasSum ?_
    simp only [SummationFilter.unconditional_filter]
    filter_upwards [eventually_ge_atTop ({a} : Finset ι)] with s hs
    exact hrowlim s (hs (Finset.mem_singleton_self a))
  -- every defect vanishes
  have heq : ∀ a b : ι, u a / x a = v b / x b := by
    intro a b
    have h1 : D a b ≤ 0 := by linarith [hinf a b]
    have h2 : 0 < B a b * (x a * x b) := mul_pos (hB a b) (mul_pos (hx a) (hx b))
    have h3 : (u a / x a - v b / x b) ^ 2 = 0 := by
      have := le_antisymm h1 (hD0 a b)
      exact (mul_eq_zero.mp this).resolve_left h2.ne'
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  obtain ⟨k⟩ := hne
  refine ⟨v k / x k, fun i => ⟨?_, ?_⟩⟩
  · rw [← heq i k, div_mul_cancel₀ _ (hx i).ne']
  · rw [← heq i k, heq i i, div_mul_cancel₀ _ (hx i).ne']

/-- **The eigenvector bound is strict** at every pair of unit vectors of `ℓ²` if the
positive subeigenvector `x` is not square-summable and all entries are positive. -/
theorem l2Form_lt_of_not_summable {B : ι → ι → ℝ} {x : ι → ℝ} {θ : ℝ}
    (hsymm : ∀ i j, B i j = B j i) (hB : ∀ i j, 0 < B i j) (hx : ∀ i, 0 < x i)
    (hsum : ∀ i, Summable fun j => B i j * x j)
    (hrow : ∀ i, ∑' j, B i j * x j ≤ θ * x i) (hx2 : ¬ Summable fun i => x i ^ 2)
    {u v : ι → ℝ} (hu : IsUnitL2 u) (hv : IsUnitL2 v) : l2Form B u v < θ := by
  by_contra hcon
  obtain ⟨c, hc⟩ := eq_mul_of_le_l2Form hsymm hB hx hsum hrow hu hv (not_lt.mp hcon)
  have hsq : ∀ i, u i ^ 2 = c ^ 2 * x i ^ 2 := fun i => by rw [(hc i).1, mul_pow]
  have hc0 : c ^ 2 ≠ 0 := by
    intro h0
    have := hu.2
    simp [hsq, h0] at this
  refine hx2 ?_
  have := hu.1
  simp only [hsq] at this
  exact (summable_mul_left_iff hc0).mp this

end General

/-! ### The subeigenvector of `H_λ` for `λ ≥ 1/2` -/

lemma hilbert_pos {lam : ℝ} (hlam : 0 < lam) (i j : ℕ) : 0 < hilbert lam i j :=
  one_div_pos.mpr (General.denom_pos hlam i j)

lemma hilbert_symm (lam : ℝ) (i j : ℕ) : hilbert lam i j = hilbert lam j i := by
  rw [hilbert, hilbert, add_comm (i : ℝ)]

/-- Partial row sums of `H_λ` against `x`, for `λ ≥ 1/2`. -/
lemma hilbert_row_partial {lam : ℝ} (hlam : 1 / 2 ≤ lam) (i N : ℕ) :
    ∑ j ∈ range N, hilbert lam i j * x j ≤ π * x i := by
  refine le_trans ?_ (T_row_bound (i + N) i)
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left N i))
      fun j _ _ => mul_nonneg (T_nonneg _ _ _) (x_nonneg j))
  have hj' : i + j < i + N := by
    have := Finset.mem_range.mp hj
    omega
  refine mul_le_mul_of_nonneg_right ?_ (x_nonneg j)
  simp only [T, hj', ↓reduceIte, hilbert]
  have h1 := General.denom_pos (l := 1 / 2) (by norm_num) i j
  exact one_div_le_one_div_of_le h1 (by linarith)

lemma hilbert_row_summable {lam : ℝ} (hlam : 1 / 2 ≤ lam) (i : ℕ) :
    Summable fun j => hilbert lam i j * x j :=
  summable_of_sum_range_le
    (fun j => mul_nonneg (hilbert_pos (by linarith) i j).le (x_nonneg j))
    fun N => hilbert_row_partial hlam i N

/-- `H_λ x ≤ π x` for `λ ≥ 1/2`. -/
lemma hilbert_row_le {lam : ℝ} (hlam : 1 / 2 ≤ lam) (i : ℕ) :
    ∑' j, hilbert lam i j * x j ≤ π * x i :=
  Real.tsum_le_of_sum_range_le
    (fun j => mul_nonneg (hilbert_pos (by linarith) i j).le (x_nonneg j))
    fun N => hilbert_row_partial hlam i N

/-- The sequence `x` is not square-summable. -/
lemma x_sq_not_summable : ¬ Summable fun m => x m ^ 2 := by
  intro h
  refine (summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast ?_
  have h1 : Summable fun m => π * x m ^ 2 := h.mul_left π
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h1
  have h2 := one_div_pi_le_u m
  rw [u, div_le_iff₀ Real.pi_pos] at h2
  have h3 : 0 ≤ x m ^ 2 := sq_nonneg _
  have h4 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ h4]
  push_cast
  nlinarith [mul_nonneg h3 Real.pi_pos.le]

/-! ### Attainment -/

/-- **The norm is not attained for `λ ≥ 1/2`** (paper Section 5): `⟨u, H_λ v⟩ < π` for
all unit vectors `u, v` of `ℓ²`. -/
theorem l2Form_hilbert_lt_pi {lam : ℝ} (hlam : 1 / 2 ≤ lam) {u v : ℕ → ℝ}
    (hu : IsUnitL2 u) (hv : IsUnitL2 v) : l2Form (hilbert lam) u v < π :=
  l2Form_lt_of_not_summable (hilbert_symm lam) (hilbert_pos (by linarith)) x_pos
    (hilbert_row_summable hlam) (hilbert_row_le hlam) x_sq_not_summable hu hv

/-- For `0 < λ < 1/2` the norm of `H_λ` is `π csc(πλ)`, and it is attained at
`x / ‖x‖` (paper Proposition `exact-eig`), in the norm of paper Section 2. -/
theorem matNorm_hilbert_attained {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1 / 2) :
    matNorm (hilbert lam) = ((π / Real.sin (π * lam) : ℝ) : EReal) ∧
      IsAttainedAt (hilbert lam)
        (fun i => General.gx lam i / Real.sqrt (∑' k, General.gx lam k ^ 2)) := by
  have hterm : ∀ i j : ℕ, hilbert lam i j * General.gx lam j
      = General.gx lam j / ((i : ℝ) + (j : ℝ) + lam) := fun i j => by
    rw [hilbert, one_div_mul_eq_div]
  have hpos : ∀ i, 0 < General.gx lam i := General.gx_pos lam h0
  have hrow : ∀ i, ∑' j, hilbert lam i j * General.gx lam j
      = π / Real.sin (π * lam) * General.gx lam i := fun i => by
    simp only [hterm]
    exact General.eigen_identity lam h0 h1 i
  have hval : 0 < π / Real.sin (π * lam) :=
    div_pos Real.pi_pos (General.sin_pi_mul_pos lam h0 (by linarith))
  refine matNorm_eq_of_eigenvector (hilbert_symm lam) (fun i j => (hilbert_pos h0 i j).le) hpos
    (fun i => ?_) hrow (General.gx_sq_summable lam h0 h1)
  -- the row sum is nonzero, so the row is summable
  by_contra hcon
  have h2 := hrow i
  rw [tsum_eq_zero_of_not_summable hcon] at h2
  exact (mul_pos hval (hpos i)).ne h2

/-- `‖H_λ‖ = π csc(πλ)` for `0 < λ ≤ 1/2`, in the norm of paper Section 2. With
`matNorm_hilbert_eq_pi` this gives the norm for every `λ > 0`. -/
theorem matNorm_hilbert_eq_csc {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) :
    matNorm (hilbert lam) = ((π / Real.sin (π * lam) : ℝ) : EReal) := by
  rcases h1.lt_or_eq with h | h
  · exact (matNorm_hilbert_attained h0 h).1
  · rw [matNorm_hilbert_eq_pi h.ge, h, mul_one_div, Real.sin_pi_div_two, div_one]

/-- **The norm of `H_λ` is attained if and only if `λ < 1/2`** (paper Section 5),
with a pair of unit vectors of `ℓ²`. -/
theorem hilbert_attained_iff {lam : ℝ} (h0 : 0 < lam) :
    (∃ u v : ℕ → ℝ, IsUnitL2 u ∧ IsUnitL2 v ∧
      ((l2Form (hilbert lam) u v : ℝ) : EReal) = matNorm (hilbert lam)) ↔ lam < 1 / 2 := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    by_contra hcon
    have hlam := not_lt.mp hcon
    rw [matNorm_hilbert_eq_pi hlam, EReal.coe_eq_coe_iff] at h
    exact (l2Form_hilbert_lt_pi hlam hu hv).ne h
  · intro h1
    obtain ⟨hw, h⟩ := (matNorm_hilbert_attained h0 h1).2
    exact ⟨_, _, hw, hw, h⟩

/-- **The norm of `H_λ` is attained if and only if `λ < 1/2`** (paper Section 5),
with a single unit vector of `ℓ²`. -/
theorem hilbert_attainedAt_iff {lam : ℝ} (h0 : 0 < lam) :
    (∃ w : ℕ → ℝ, IsAttainedAt (hilbert lam) w) ↔ lam < 1 / 2 := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact (hilbert_attained_iff h0).mp ⟨w, w, hw, hw, h⟩
  · exact fun h1 => ⟨_, (matNorm_hilbert_attained h0 h1).2⟩

/-! ### The same in Mathlib's `ℓ²` -/

lemma lp_summable_sq (f : lp (fun _ : ℕ => ℝ) 2) : Summable fun i => f i ^ 2 := by
  have h := (lp.memℓp f).summable (by simp)
  refine h.congr fun i => ?_
  rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by simp, Real.rpow_natCast, Real.norm_eq_abs,
    sq_abs]

lemma lp_norm_sq (f : lp (fun _ : ℕ => ℝ) 2) : ‖f‖ ^ 2 = ∑' i, f i ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp) f
  rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by simp, Real.rpow_natCast] at h
  rw [h]
  exact tsum_congr fun i => by rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

lemma isUnitL2_of_norm_eq_one {f : lp (fun _ : ℕ => ℝ) 2} (hf : ‖f‖ = 1) :
    IsUnitL2 fun i => f i :=
  ⟨lp_summable_sq f, by rw [← lp_norm_sq, hf, one_pow]⟩

lemma l2Form_hilbert_eq_tsum {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hfin : General.FiniteBound lam C) (f g : lp (fun _ : ℕ => ℝ) 2) :
    l2Form (hilbert lam) (fun i => f i) (fun j => g j)
      = ∑' q : ℕ × ℕ, f q.1 * g q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + lam) := by
  have hs := General.summable_of_finite_bound hlam hC hfin f g
  rw [hs.tsum_prod' hs.prod_factor, l2Form]
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by rw [hilbert]; ring

/-- The values of the form at unit vectors of `ℓ²` stay strictly below `π` for
`λ ≥ 1/2`, in absolute value. -/
theorem abs_lt_pi_of_mem_bilinValuesL2 {lam c : ℝ} (hlam : 1 / 2 ≤ lam)
    (hc : c ∈ General.bilinValuesL2 lam) : |c| < π := by
  obtain ⟨f, g, hf, hg, rfl⟩ := hc
  have h0 : (0 : ℝ) < lam := by linarith
  rw [← l2Form_hilbert_eq_tsum h0 Real.pi_pos.le (General.finiteBound_pi hlam), abs_lt]
  refine ⟨?_, l2Form_hilbert_lt_pi hlam (isUnitL2_of_norm_eq_one hf)
    (isUnitL2_of_norm_eq_one hg)⟩
  have hneg : IsUnitL2 fun i => -f i := by simpa [IsUnitL2] using isUnitL2_of_norm_eq_one hf
  have h := l2Form_hilbert_lt_pi hlam hneg (isUnitL2_of_norm_eq_one hg)
  have h2 : l2Form (hilbert lam) (fun i => -f i) (fun j => g j)
      = -l2Form (hilbert lam) (fun i => f i) (fun j => g j) := by
    simp only [l2Form, neg_mul, tsum_neg]
  linarith

/-- **Hilbert's inequality is strict** for `λ ≥ 1/2`: if `f, g ∈ ℓ²` are nonzero, then
`|∑_{i,j} f i * g j / (i + j + λ)| < π ‖f‖ ‖g‖`. -/
theorem hilbert_inequality_l2_strict {lam : ℝ} (hlam : 1 / 2 ≤ lam)
    {f g : lp (fun _ : ℕ => ℝ) 2} (hf : f ≠ 0) (hg : g ≠ 0) :
    |∑' q : ℕ × ℕ, f q.1 * g q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + lam)| < π * ‖f‖ * ‖g‖ := by
  have hf0 : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
  set a := ‖f‖⁻¹ with ha
  set b := ‖g‖⁻¹ with hb
  have ha0 : 0 < a := inv_pos.mpr hf0
  have hb0 : 0 < b := inv_pos.mpr hg0
  have hterm : ∀ q : ℕ × ℕ,
      (a • f) q.1 * (b • g) q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + lam)
        = a * b * (f q.1 * g q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + lam)) := by
    intro q
    rw [lp.coeFn_smul, lp.coeFn_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h := abs_lt_pi_of_mem_bilinValuesL2 hlam
    (c := ∑' q : ℕ × ℕ, (a • f) q.1 * (b • g) q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + lam))
    ⟨a • f, b • g, ?_, ?_, rfl⟩
  · rw [tsum_congr hterm, tsum_mul_left, abs_mul, abs_of_pos (mul_pos ha0 hb0)] at h
    calc |∑' q : ℕ × ℕ, f q.1 * g q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + lam)|
        = (a * b * |∑' q : ℕ × ℕ, f q.1 * g q.2 / ((q.1 : ℝ) + (q.2 : ℝ) + lam)|)
            * (‖f‖ * ‖g‖) := by
          rw [ha, hb]; field_simp
      _ < π * (‖f‖ * ‖g‖) := mul_lt_mul_of_pos_right h (mul_pos hf0 hg0)
      _ = π * ‖f‖ * ‖g‖ := by ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha0, ha, inv_mul_cancel₀ hf0.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0, hb, inv_mul_cancel₀ hg0.ne']

/-- For `λ ≥ 1/2` the values of the form at unit vectors of `ℓ²` have least upper
bound `π`. -/
theorem isLUB_bilinValuesL2 {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    IsLUB (General.bilinValuesL2 lam) π := by
  have h0 : (0 : ℝ) < lam := by linarith
  have hfin := General.finiteBound_pi hlam
  refine ⟨fun c hc => ((le_abs_self c).trans_lt (abs_lt_pi_of_mem_bilinValuesL2 hlam hc)).le,
    fun b hb => ?_⟩
  rw [← EReal.coe_le_coe_iff, ← matNorm_hilbert_eq_pi hlam]
  refine matNorm_le fun u v hu hv => ?_
  rw [EReal.coe_le_coe_iff]
  have hmem : ∀ w : ℕ →₀ ℝ, Memℓp (fun i => w i) (2 : ℝ≥0∞) := fun w => by
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := w.support) fun i hi => ?_
    simp [Finsupp.notMem_support_iff.mp hi]
  have hnorm : ∀ w : ℕ →₀ ℝ, normSq w = 1 →
      ‖(⟨fun i => w i, hmem w⟩ : lp (fun _ : ℕ => ℝ) 2)‖ = 1 := fun w hw => by
    have h1 := lp_norm_sq (⟨fun i => w i, hmem w⟩ : lp (fun _ : ℕ => ℝ) 2)
    have h2 : ∑' i, w i ^ 2 = 1 := (isUnitL2_coe hw).2
    have h3 : ‖(⟨fun i => w i, hmem w⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ^ 2 = 1 := h1.trans h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
  refine hb ⟨⟨fun i => u i, hmem u⟩, ⟨fun i => v i, hmem v⟩, hnorm u hu, hnorm v hv, ?_⟩
  rw [← l2Form_hilbert_eq_tsum h0 Real.pi_pos.le hfin]
  exact (l2Form_coe _ u v).symm

/-- **No greatest value on `ℓ²`** for `λ ≥ 1/2`; compare `schur_norm_attained_l2`. -/
theorem not_isGreatest_bilinValuesL2 {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    ¬ ∃ c, IsGreatest (General.bilinValuesL2 lam) c := by
  rintro ⟨c, hc⟩
  have h1 : c = π := hc.isLUB.unique (isLUB_bilinValuesL2 hlam)
  have h2 := abs_lt_pi_of_mem_bilinValuesL2 hlam hc.1
  rw [h1, abs_of_pos Real.pi_pos] at h2
  exact lt_irrefl _ h2

end HilbertPi
