/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.AsPrinted
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Claims made in the text

Statements that the paper makes in passing, in its displays, proofs and remarks, and that no
other file states.

* Section 2: `matNorm_hilbert_le_iff` — Hilbert's inequality with constant `C` is the statement
  `‖H‖ ≤ C`.
* Section 3: the first values and the generating function of `x`; the sums `c_k`
  (`convCoeff`) and the recursion in the proof of Proposition `extremal`; Wallis's product;
  the ratio and the product formula for `u`; strictness of the domination; the half-Hilbert
  matrix with entries `1/(i+j+1)`.
* Section 4: the case `λ = 1/2`; the exchange of `x` and `y`; `‖T_{n,λ}‖ → ‖H_λ‖`.
* Section 5: the two hypergeometric formulas; the defect in the proof of Proposition
  `not-attained`.
-/

namespace HilbertPi

open Finset Filter Topology
open scoped Real ENNReal

/-! ### Section 2 -/

/-- A square-summable sequence as an element of `ℓ²`. -/
noncomputable def toL2 (a : ℕ → ℝ) (ha : Summable fun i => a i ^ 2) : lp (fun _ : ℕ => ℝ) 2 :=
  ⟨a, memℓp_gen (by simpa using ha)⟩

lemma norm_toL2 (a : ℕ → ℝ) (ha : Summable fun i => a i ^ 2) :
    ‖toL2 a ha‖ = √(∑' i, a i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq]
  rfl

/-- Hilbert's inequality with constant `C`, for all square-summable sequences and with
convergence of the double series, is exactly the statement `‖H_λ‖ ≤ C` (paper Section 2). -/
theorem matNorm_hilbert_le_iff {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    matNorm (hilbert lam) ≤ (C : EReal) ↔
      ∀ a b : ℕ → ℝ, Summable (fun i => a i ^ 2) → Summable (fun i => b i ^ 2) →
        (Summable fun q : ℕ × ℕ => a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + lam)) ∧
        ∑' q : ℕ × ℕ, a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + lam)
          ≤ C * √(∑' i, a i ^ 2) * √(∑' i, b i ^ 2) := by
  constructor
  · intro h a b ha hb
    have hC0 : 0 ≤ C := bound_nonneg h
    have hfin : General.FiniteBound lam C := fun N u v => by
      refine le_trans (le_of_eq ?_) (sum_sum_le h (range N) (range N) u v)
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hilbert]
      ring
    have h2 := General.tsum_abs_le_of_finite_bound hlam hC0 hfin (toL2 a ha) (toL2 b hb)
    rw [norm_toL2, norm_toL2] at h2
    exact ⟨General.summable_of_finite_bound hlam hC0 hfin (toL2 a ha) (toL2 b hb),
      (le_abs_self _).trans h2⟩
  · intro h
    refine matNorm_le fun u v hu hv => ?_
    rw [EReal.coe_le_coe_iff]
    obtain ⟨hs, hle⟩ := h u v (isUnitL2_coe hu).1 (isUnitL2_coe hv).1
    rw [(isUnitL2_coe hu).2, (isUnitL2_coe hv).2, Real.sqrt_one, mul_one, mul_one] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [hs.tsum_prod' hs.prod_factor, ← l2Form_coe, l2Form]
    refine tsum_congr fun i => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [hilbert]
    ring

/-! ### Section 3 -/

/-- `x_0 = 1`, `x_1 = 1/2`, `x_2 = 3/8`, `x_3 = 5/16`. -/
lemma x_values : x 0 = 1 ∧ x 1 = 1 / 2 ∧ x 2 = 3 / 8 ∧ x 3 = 5 / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [x, Nat.centralBinom, Nat.choose]

/-- The generating function `∑ x_i z^i = (1 - z)^{-1/2}`. -/
theorem hasSum_x_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun i => x i * z ^ i) ((1 - z) ^ (-(1 / 2 : ℝ))) := by
  simpa only [General.gx_half_eq] using General.hasSum_gx_mul_pow (1 / 2) hz

/-- `x_i = (-1)^i C(-1/2, i)`. -/
theorem x_eq_choose (i : ℕ) : x i = (-1) ^ i * Ring.choose (-(1 / 2 : ℝ)) i := by
  rw [← General.gx_eq_choose, General.gx_half_eq]

/-- The matrix `M n` is symmetric. -/
lemma M_symm (n i j : ℕ) : M n i j = M n j i := by simp only [M, Nat.add_comm i j]

/-- `F(i) = ∑_j A_n(i+j) x_j = x_i + ⋯ + x_{n-1}` (proof of paper Theorem `eig-half`). -/
lemma sum_A_mul_x (n i : ℕ) : ∑ j ∈ range n, A n (i + j) * x j = ∑ s ∈ Ico i n, x s := by
  rw [F_eq, sum_Ico_eq_sum_range]
  exact sum_congr rfl fun s _ => by rw [add_comm]

/-- `c_k = ∑ x_i x_j` over `0 ≤ i, j ≤ n-1` with `i + j = k` (proof of paper Proposition
`extremal`). -/
noncomputable def convCoeff (n k : ℕ) : ℝ :=
  ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 = k), x p.1 * x p.2

/-- `c_k = 1` for `k ≤ n - 1`. -/
theorem convCoeff_eq_one {n k : ℕ} (h : k < n) : convCoeff n k = 1 := by
  have hset : (range n ×ˢ range n).filter (fun p : ℕ × ℕ => p.1 + p.2 = k) = antidiagonal k := by
    ext p
    simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
    omega
  rw [convCoeff, hset, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact conv k

/-- `c_k > 0` for `n ≤ k ≤ 2n - 2`. -/
theorem convCoeff_pos {n k : ℕ} (h : n ≤ k) (h2 : k + 2 ≤ 2 * n) : 0 < convCoeff n k := by
  refine sum_pos (fun p _ => mul_pos (x_pos _) (x_pos _)) ⟨(n - 1, k - (n - 1)), ?_⟩
  simp only [mem_filter, mem_product, mem_range]
  omega

/-- `∑_k c_k h_k = ⟨x, B x⟩` for `B[i,j] = h_{i+j}`. -/
theorem sum_convCoeff_mul (n : ℕ) (h : ℕ → ℝ) :
    ∑ k ∈ range (2 * n - 1), convCoeff n k * h k
      = ∑ i ∈ range n, ∑ j ∈ range n, x i * h (i + j) * x j := by
  rw [← sum_product' (range n) (range n) fun i j => x i * h (i + j) * x j,
    ← sum_fiberwise_of_maps_to (s := range n ×ˢ range n) (t := range (2 * n - 1))
      (g := fun p => p.1 + p.2) fun p hp => by
        simp only [mem_product, mem_range] at hp ⊢
        omega]
  refine sum_congr rfl fun k _ => ?_
  rw [convCoeff, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]
  ring

/-- Equality in the extremal property determines the profile: `h_k = 0` for `k ≥ n`,
`B x = x`, and `h_i = x_i - ∑_{1 ≤ j ≤ n-1-i} h_{i+j} x_j`. -/
theorem profile_recursion {n : ℕ} {h : ℕ → ℝ} (hA : Admissible n h)
    (heq : ∑ k ∈ range n, h k = ∑ m ∈ range n, x m ^ 2) :
    (∀ k, n ≤ k → k + 2 ≤ 2 * n → h k = 0) ∧
      (∀ i, i < n → ∑ j ∈ range n, h (i + j) * x j = x i) ∧
      ∀ i, i < n → h i = x i - ∑ j ∈ Icc 1 (n - 1 - i), h (i + j) * x j := by
  have h0 : ∀ k, n ≤ k → k + 2 ≤ 2 * n → h k = 0 := fun k h1 h2 => by
    have := tail_eq_zero hA heq (i := n - 1) (j := k - (n - 1)) (by omega) (by omega) (by omega)
    rwa [show n - 1 + (k - (n - 1)) = k by omega] at this
  have h1 : ∀ i, i < n → ∑ j ∈ range n, h (i + j) * x j = x i := fun i hi =>
    fixed_of_eq hA heq hi
  refine ⟨h0, h1, fun i hi => ?_⟩
  have e := h1 i hi
  have hs : ∑ j ∈ range n, h (i + j) * x j
      = h i * x 0 + ∑ j ∈ Icc 1 (n - 1 - i), h (i + j) * x j := by
    have hsub : insert 0 (Icc 1 (n - 1 - i)) ⊆ range n := by
      intro j hj
      simp only [mem_insert, mem_Icc, mem_range] at hj ⊢
      omega
    rw [← sum_subset hsub fun j hj hj2 => ?_, sum_insert (by simp)]
    · simp
    · simp only [mem_insert, mem_Icc, mem_range, not_or, not_and, not_le] at hj hj2
      rw [h0 (i + j) (by omega) (by omega), zero_mul]
  rw [hs, x_zero, mul_one] at e
  linarith

/-- `x_m² ≥ 1/(π(m+1/2))`. -/
lemma one_div_le_x_sq (m : ℕ) : 1 / (π * ((m : ℝ) + 1 / 2)) ≤ x m ^ 2 := by
  have h := one_div_pi_le_u m
  rw [u, div_le_iff₀ Real.pi_pos] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `x_m² ~ 1/(π m)`. -/
theorem tendsto_mul_x_sq : Tendsto (fun m : ℕ => (m : ℝ) * x m ^ 2) atTop (𝓝 (1 / π)) := by
  have h1 : Tendsto (fun m : ℕ => x m ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => sq_nonneg _) (fun m => (x_sq_le m).trans ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 := wallis.2.1.sub (h1.const_mul (1 / 2))
  simp only [mul_zero, sub_zero] at h2
  refine h2.congr fun m => ?_
  rw [u]
  ring

/-- **Wallis's product**, as displayed: `π/2 = ∏_{k ≥ 1} (2k/(2k-1)) (2k/(2k+1))`. -/
theorem tendsto_wallis_product :
    Tendsto (fun m : ℕ => ∏ k ∈ Icc 1 m, 2 * (k : ℝ) / (2 * k - 1) * (2 * k / (2 * k + 1))) atTop
      (𝓝 (π / 2)) := by
  refine Real.Wallis.tendsto_W_nhds_pi_div_two.congr fun m => ?_
  induction m with
  | zero => simp [Real.Wallis.W]
  | succ m ih =>
    rw [Real.Wallis.W_succ, ih, prod_Icc_succ_top (by omega)]
    push_cast
    have e1 : 2 * ((m : ℝ) + 1) - 1 = 2 * m + 1 := by ring
    have e2 : 2 * ((m : ℝ) + 1) + 1 = 2 * m + 3 := by ring
    have e3 : 2 * ((m : ℝ) + 1) = 2 * m + 2 := by ring
    rw [e1, e2, e3]

/-- `u_{m+1}/u_m = (4m²+8m+3)/(4m²+8m+4) < 1`. -/
theorem u_succ_div (m : ℕ) :
    u (m + 1) / u m = (4 * (m : ℝ) ^ 2 + 8 * m + 3) / (4 * m ^ 2 + 8 * m + 4) ∧
      u (m + 1) / u m < 1 := by
  refine ⟨?_, (div_lt_one (u_pos m)).mpr (u_succ_lt m)⟩
  have hx := (x_pos m).ne'
  have h1 : (4 * (m : ℝ) ^ 2 + 8 * m + 4) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
  rw [u, u, x_succ]
  push_cast
  field_simp
  ring

/-- `2 u_m = ∏_{k ≤ m} (2k-1)(2k+1)/(2k)²`. -/
theorem two_mul_u_eq_prod (m : ℕ) :
    2 * u m = ∏ k ∈ Icc 1 m, (2 * (k : ℝ) - 1) * (2 * k + 1) / (2 * k) ^ 2 := by
  induction m with
  | zero => norm_num [u, x_zero]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ← ih, u, u, x_succ]
    push_cast
    field_simp
    ring

/-- The domination is strict on and above the anti-diagonal. -/
lemma one_div_pi_mul_T_lt_M {n i j : ℕ} (h : i + j < n) : 1 / π * T n i j < M n i j := by
  rw [one_div_mul_eq_div, div_lt_iff₀ Real.pi_pos, mul_comm]
  exact T_lt_pi_mul_M h

/-- The half-Hilbert matrix of the introduction, with entries `1/(i+j+1)`, has norm at most
`π`. -/
theorem matNorm_halfHilbert_le (n : ℕ) : matNorm (fun i j : Fin n =>
    if (i : ℕ) + j < n then 1 / ((i : ℝ) + j + 1) else 0) ≤ ((π : ℝ) : EReal) := by
  refine (matNorm_mono (B := fun i j : Fin n => T n i j) (fun i j => ?_) fun i j => ?_).trans
    (matNorm_T_le n)
  · split_ifs <;> positivity
  · rw [T]
    split_ifs
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact le_rfl

/-- The first steps of the display in the proof of paper Corollary `hilbert`. -/
lemma sum_div_add_one_le (N : ℕ) (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ range N, ∑ j ∈ range N, a i * b j / ((i : ℝ) + j + 1)
        ≤ ∑ i ∈ range N, ∑ j ∈ range N, a i * b j / ((i : ℝ) + j + 1 / 2) ∧
      ∑ i ∈ range N, ∑ j ∈ range N, a i * b j / ((i : ℝ) + j + 1 / 2)
        = ∑ i ∈ range N, ∑ j ∈ range N, a i * T (2 * N) i j * b j := by
  refine ⟨sum_le_sum fun i _ => sum_le_sum fun j _ => ?_,
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_⟩
  · exact div_le_div_of_nonneg_left (mul_nonneg (ha i) (hb j)) (by positivity) (by linarith)
  · have hij : i + j < 2 * N := by
      rw [mem_range] at hi hj
      omega
    simp only [T, hij, ↓reduceIte]
    ring

namespace General

/-! ### Section 4 -/

/-- For `λ = 1/2` the matrix of Section 4 is the matrix of the warm-up. -/
lemma M_half_eq (n i j : ℕ) : M (1 / 2) n i j = HilbertPi.M n i j := by
  simp only [M, HilbertPi.M, A, HilbertPi.A, gx_half_eq, gy_half_eq]

/-- For `λ = 1/2` the half-Hilbert matrix of Section 4 is that of the warm-up. -/
lemma T_half_eq (n i j : ℕ) : T (1 / 2) n i j = HilbertPi.T n i j := rfl

/-- `F(i) = ∑_j A_n(i+j) x_j = x_i + ⋯ + x_{n-1}` (paper Section 4). -/
lemma sum_A_mul_gx (l : ℝ) (n i : ℕ) :
    ∑ j ∈ range n, A l n (i + j) * gx l j = ∑ s ∈ Ico i n, gx l s := by
  rw [F_eq, sum_Ico_eq_sum_range]
  exact sum_congr rfl fun s _ => by rw [add_comm]

/-- Exchanging `x` and `y` in the correlations gives those for `1 - λ`. -/
lemma A_one_sub (l : ℝ) (n k : ℕ) :
    A (1 - l) n k = ∑ t ∈ range (n - k), gx l t * gy l (t + k) := by
  rw [A]
  refine sum_congr rfl fun t _ => ?_
  rw [gx_one_sub, ← gx_one_sub (1 - l), sub_sub_cancel]

/-- `π csc(πλ)` is symmetric under `λ ↦ 1 - λ`. -/
lemma csc_one_sub (l : ℝ) : π / Real.sin (π * (1 - l)) = π / Real.sin (π * l) := by
  rw [mul_one_sub, Real.sin_pi_sub]

/-- The summand of the telescoping lemma is a hypergeometric term in `t`. -/
lemma gosper_term_ratio {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (t k : ℕ) :
    gy l (t + 1) * gx l (t + 1 + k) / (((t + 1 : ℕ) : ℝ) + k + 1)
        / (gy l t * gx l (t + k) / ((t : ℝ) + k + 1))
      = ((t : ℝ) + 1 - l) * (t + k + l) / ((t + 1) * (t + k + 2)) := by
  have hy := (gy_pos l h1 t).ne'
  have hx := (gx_pos l h0 (t + k)).ne'
  rw [gy_succ, show t + 1 + k = t + k + 1 by ring, gx_succ]
  push_cast
  rw [show (t : ℝ) + 1 + k + 1 = t + k + 2 by ring]
  have e1 : (t : ℝ) + k + 1 ≠ 0 := by positivity
  have e2 : (t : ℝ) + k + 2 ≠ 0 := by positivity
  have e3 : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **`‖T_{n,λ}‖ → ‖H_λ‖`** for every `λ > 0`: the norm of the half-Hilbert matrices has the
norm of the infinite matrix as its limit. -/
theorem tendsto_matNorm_T {l : ℝ} (h0 : 0 < l) :
    Tendsto (fun n => matNorm (fun i j : Fin n => T l n i j)) atTop (𝓝 (matNorm (hilbert l))) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc =>
    Eventually.of_forall fun n => (matNorm_T_le_matNorm_hilbert h0 n).trans_lt hc⟩
  rw [matNorm, lt_sSup_iff] at hc
  obtain ⟨_, ⟨u, v, hu, hv, rfl⟩, hlt⟩ := hc
  obtain ⟨N, hN⟩ := (u.support ∪ v.support).exists_nat_subset_range
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  refine hlt.trans_le ?_
  have hsu : ∀ i ∈ u.support, i < N := fun i hi => mem_range.mp (hN (mem_union_left _ hi))
  have hsv : ∀ i ∈ v.support, i < N := fun i hi => mem_range.mp (hN (mem_union_right _ hi))
  let r : (ℕ →₀ ℝ) → (Fin n →₀ ℝ) := fun w => w.comapDomain Fin.val Fin.val_injective.injOn
  have hr : ∀ w : ℕ →₀ ℝ, (∀ i ∈ w.support, i < N) →
      (r w).embDomain Fin.valEmbedding = w := fun w hw =>
    Finsupp.embDomain_comapDomain (f := Fin.valEmbedding) fun i hi =>
      ⟨⟨i, by have := hw i hi; omega⟩, rfl⟩
  have hnorm : ∀ w : Fin n →₀ ℝ, normSq (w.embDomain Fin.valEmbedding) = normSq w := fun w => by
    rw [normSq, Finsupp.support_embDomain, sum_map, normSq]
    exact sum_congr rfl fun i _ => by rw [Finsupp.embDomain_apply_self]
  have hp : pairing (hilbert l) u v = pairing (fun i j : Fin n => T l n i j) (r u) (r v) := by
    conv_lhs => rw [← hr u hsu, ← hr v hsv]
    simp only [pairing, Finsupp.support_embDomain, sum_map, Finsupp.embDomain_apply_self]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hi' : (i : ℕ) < N := hsu i (by simpa [r] using hi)
    have hj' : (j : ℕ) < N := hsv j (by simpa [r] using hj)
    have hij : (i : ℕ) + j < n := by omega
    simp only [T, hilbert, Fin.valEmbedding_apply, hij, ↓reduceIte]
  rw [hp]
  exact pairing_le_matNorm _ (by rw [← hnorm, hr u hsu, hu]) (by rw [← hnorm, hr v hsv, hv])

/-! ### Section 5 -/

lemma eval_ascPochhammer_eq_prod (a : ℝ) (n : ℕ) :
    Polynomial.eval a (ascPochhammer ℝ n) = ∏ t ∈ range n, ((t : ℝ) + a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ, add_comm a]

lemma gx_eq_ascPochhammer (l : ℝ) (n : ℕ) :
    gx l n = (n.factorial : ℝ)⁻¹ * Polynomial.eval l (ascPochhammer ℝ n) := by
  rw [gx, eval_ascPochhammer_eq_prod, prod_div_distrib, ← prod_range_add_one_eq_factorial]
  push_cast
  rw [div_eq_inv_mul]

/-- `∑ x_i² = ₂F₁(λ, λ; 1; 1)` (paper Section 5, first remark). -/
theorem tsum_gx_sq_eq_hypergeometric (l : ℝ) :
    ∑' i, gx l i ^ 2 = ordinaryHypergeometric (𝔸 := ℝ) l l 1 (1 : ℝ) := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n => ?_
  have h1 : Polynomial.eval (1 : ℝ) (ascPochhammer ℝ n) = n.factorial := by
    rw [eval_ascPochhammer_eq_prod, ← prod_range_add_one_eq_factorial]
    push_cast
    rfl
  rw [h1, gx_eq_ascPochhammer, one_pow, smul_eq_mul, mul_one]
  ring

/-- `F(a) = (1/a) ₂F₁(λ, a; a+1; 1)` for `a > 0` (paper Section 5, last remark). -/
theorem rowSum_eq_hypergeometric (l : ℝ) {a : ℝ} (ha : 0 < a) :
    rowSum l a = 1 / a * ordinaryHypergeometric (𝔸 := ℝ) l a (a + 1) (1 : ℝ) := by
  rw [rowSum, ordinaryHypergeometric_eq_tsum]
  simp only
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hq : 0 < ∏ t ∈ range n, ((t : ℝ) + (a + 1)) := prod_pos fun t _ => by positivity
  have h : (∏ t ∈ range n, ((t : ℝ) + a)) * (n + a) = a * ∏ t ∈ range n, ((t : ℝ) + (a + 1)) := by
    rw [← prod_range_succ, prod_range_succ' (fun t : ℕ => (t : ℝ) + a), mul_comm]
    push_cast
    rw [zero_add]
    congr 1
    exact prod_congr rfl fun t _ => by ring
  have hn : (0 : ℝ) < n + a := by positivity
  rw [gx_eq_ascPochhammer, eval_ascPochhammer_eq_prod, eval_ascPochhammer_eq_prod,
    eval_ascPochhammer_eq_prod, one_pow, smul_eq_mul, mul_one]
  have := hq.ne'
  field_simp
  linear_combination (-(∏ t ∈ range n, ((t : ℝ) + l))) * h

/-- For `λ ≥ 1/2` and `u, v ∈ ℓ²` the double series `∑ u_i v_j / (i+j+λ)` converges
absolutely. -/
lemma summable_hilbert_of_half_le {lam : ℝ} (h : 1 / 2 ≤ lam) {u v : ℕ → ℝ}
    (hu : Summable fun i => u i ^ 2) (hv : Summable fun i => v i ^ 2) :
    Summable fun q : ℕ × ℕ => u q.1 * v q.2 / ((q.1 : ℝ) + q.2 + lam) :=
  summable_of_finite_bound (by linarith) Real.pi_pos.le (finiteBound_pi h) (toL2 u hu) (toL2 v hv)

/-- The weighted series in the proof of paper Proposition `not-attained`. -/
lemma summable_weighted {lam : ℝ} (h : 1 / 2 ≤ lam) {w : ℕ → ℝ} (hw : Summable fun i => w i ^ 2) :
    (Summable fun q : ℕ × ℕ =>
        hilbert lam q.1 q.2 * (HilbertPi.x q.2 / HilbertPi.x q.1 * w q.1 ^ 2)) ∧
      ∑' q : ℕ × ℕ, hilbert lam q.1 q.2 * (HilbertPi.x q.2 / HilbertPi.x q.1 * w q.1 ^ 2)
        ≤ π * ∑' i, w i ^ 2 := by
  have hH : ∀ i j, 0 < hilbert lam i j := hilbert_pos (by linarith)
  have hrow := fun i => hilbert_row_summable h i
  have hrw : ∀ i, (fun j => hilbert lam i j * (HilbertPi.x j / HilbertPi.x i * w i ^ 2))
      = fun j => w i ^ 2 / HilbertPi.x i * (hilbert lam i j * HilbertPi.x j) := fun i => by
    funext j
    ring
  have hs1 : ∀ i, Summable fun j => hilbert lam i j * (HilbertPi.x j / HilbertPi.x i * w i ^ 2) :=
    fun i => by
      rw [hrw]
      exact (hrow i).mul_left _
  have hle : ∀ i, ∑' j, hilbert lam i j * (HilbertPi.x j / HilbertPi.x i * w i ^ 2)
      ≤ π * w i ^ 2 := fun i => by
    rw [hrw, tsum_mul_left]
    have hx := HilbertPi.x_pos i
    calc w i ^ 2 / HilbertPi.x i * ∑' j, hilbert lam i j * HilbertPi.x j
        ≤ w i ^ 2 / HilbertPi.x i * (π * HilbertPi.x i) :=
          mul_le_mul_of_nonneg_left (hilbert_row_le h i) (by positivity)
      _ = π * w i ^ 2 := by field_simp
  have hnn : ∀ q : ℕ × ℕ,
      0 ≤ hilbert lam q.1 q.2 * (HilbertPi.x q.2 / HilbertPi.x q.1 * w q.1 ^ 2) := fun q =>
    mul_nonneg (hH q.1 q.2).le
      (mul_nonneg (div_nonneg (HilbertPi.x_nonneg _) (HilbertPi.x_nonneg _)) (sq_nonneg _))
  have hs2 : Summable fun i =>
      ∑' j, hilbert lam i j * (HilbertPi.x j / HilbertPi.x i * w i ^ 2) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => hnn (i, j)) hle (hw.mul_left π)
  have hS := (summable_prod_of_nonneg hnn).mpr ⟨hs1, hs2⟩
  refine ⟨hS, ?_⟩
  rw [hS.tsum_prod' hs1, ← tsum_mul_left]
  exact hs2.tsum_le_tsum hle (hw.mul_left π)

/-- **The defect** (proof of paper Proposition `not-attained`): for `λ ≥ 1/2` and unit vectors
`u, v ∈ ℓ²`, half the sum of `H_λ[i,j] x_i x_j (u_i/x_i - v_j/x_j)²` is at most
`π - ⟨u, H_λ v⟩`. -/
theorem half_tsum_defect_le {lam : ℝ} (h : 1 / 2 ≤ lam) {u v : ℕ → ℝ}
    (hu : IsUnitL2 u) (hv : IsUnitL2 v) :
    (Summable fun q : ℕ × ℕ => hilbert lam q.1 q.2 * (HilbertPi.x q.1 * HilbertPi.x q.2)
        * (u q.1 / HilbertPi.x q.1 - v q.2 / HilbertPi.x q.2) ^ 2) ∧
      1 / 2 * ∑' q : ℕ × ℕ, hilbert lam q.1 q.2 * (HilbertPi.x q.1 * HilbertPi.x q.2)
          * (u q.1 / HilbertPi.x q.1 - v q.2 / HilbertPi.x q.2) ^ 2
        ≤ π - ∑' q : ℕ × ℕ, u q.1 * v q.2 / ((q.1 : ℝ) + q.2 + lam) := by
  obtain ⟨hA, hA'⟩ := summable_weighted h hu.1
  obtain ⟨hB, hB'⟩ := summable_weighted h hv.1
  rw [hu.2, mul_one] at hA'
  rw [hv.2, mul_one] at hB'
  have hBs := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hB
  have hBt := (Equiv.prodComm ℕ ℕ).tsum_eq
    (fun q : ℕ × ℕ => hilbert lam q.1 q.2 * (HilbertPi.x q.2 / HilbertPi.x q.1 * v q.1 ^ 2))
  have hUV := summable_hilbert_of_half_le h hu.1 hv.1
  have hT : ∀ q : ℕ × ℕ, hilbert lam q.1 q.2 * (HilbertPi.x q.1 * HilbertPi.x q.2)
        * (u q.1 / HilbertPi.x q.1 - v q.2 / HilbertPi.x q.2) ^ 2
      = hilbert lam q.1 q.2 * (HilbertPi.x q.2 / HilbertPi.x q.1 * u q.1 ^ 2)
        + hilbert lam q.2 q.1 * (HilbertPi.x q.1 / HilbertPi.x q.2 * v q.2 ^ 2)
        - 2 * (u q.1 * v q.2 / ((q.1 : ℝ) + q.2 + lam)) := fun q => by
    have h1 := (HilbertPi.x_pos q.1).ne'
    have h2 := (HilbertPi.x_pos q.2).ne'
    have hl : 0 < lam := by linarith
    have h3 : (q.1 : ℝ) + q.2 + lam ≠ 0 := by positivity
    rw [hilbert_symm lam q.2 q.1, hilbert]
    field_simp
    ring
  simp only [hT]
  refine ⟨(hA.add hBs).sub (hUV.mul_left 2), ?_⟩
  have e := ((hA.hasSum.add hBs.hasSum).sub (hUV.hasSum.mul_left 2)).tsum_eq
  have e3 : ∑' q : ℕ × ℕ, (hilbert lam q.1 q.2 * (HilbertPi.x q.2 / HilbertPi.x q.1 * u q.1 ^ 2)
        + hilbert lam q.2 q.1 * (HilbertPi.x q.1 / HilbertPi.x q.2 * v q.2 ^ 2)
        - 2 * (u q.1 * v q.2 / ((q.1 : ℝ) + q.2 + lam)))
      ≤ π + π - 2 * ∑' q : ℕ × ℕ, u q.1 * v q.2 / ((q.1 : ℝ) + q.2 + lam) := by
    refine le_trans (le_of_eq e) ?_
    have hB2 := hBt.le.trans hB'
    simp only [Function.comp_apply] at hB2 ⊢
    linarith
  linarith

end General

end HilbertPi
