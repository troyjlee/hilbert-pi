/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.HalfHilbert
import HilbertPi.General.Beta

/-!
# Paper Section 4 as printed

The statements of the paper's Section 4 that the other files prove in a different form:

* `matNorm_M`, `M_pos` — Theorem `eig-gen` (`‖M_n‖ = 1`) and the positivity in
  Corollary `closed-gen`;
* `gammaRatio`, `le_gammaRatio`, `gammaRatio_le` — `g(a) = Γ(a+λ)/Γ(a)` and Wendel's
  bounds (Lemma `gamma-tools`);
* `domRatio` and `M_eq_domRatio`, `one_le_domRatio`, `domRatio_succ_lt`, `domRatio_le`,
  `tendsto_domRatio` — the factor `R_n(k)` of Theorem `dom-gen`;
* `matNorm_T_le`, `matNorm_hilbert_le`, `hilbert_le_hilbert_half` — Theorem `main`, in the
  norm of Section 2;
* the facts about `x`, `y` and `π csc(πλ)` stated in the text.
-/

namespace HilbertPi.General

open Finset Filter Topology
open scoped Real

/-! ### The two sequences -/

/-- `x` is strictly decreasing for `0 < λ < 1`. -/
theorem gx_strictAnti {l : ℝ} (h0 : 0 < l) (h1 : l < 1) : StrictAnti (gx l) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  rw [gx_succ]
  refine mul_lt_of_lt_one_right (gx_pos l h0 i) ?_
  rw [div_lt_one (by positivity)]
  linarith

/-- `y` is strictly decreasing for `0 < λ < 1`. -/
theorem gy_strictAnti {l : ℝ} (h0 : 0 < l) (h1 : l < 1) : StrictAnti (gy l) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  rw [gy_succ]
  refine mul_lt_of_lt_one_right (gy_pos l h1 i) ?_
  rw [div_lt_one (by positivity)]
  linarith

/-- At `λ = 1/2` the dual sequence is the sequence of the warm-up (compare `gx_half_eq`). -/
lemma gy_half_eq (i : ℕ) : gy (1 / 2) i = HilbertPi.x i := by
  rw [← gx_one_sub, ← gx_half_eq]
  norm_num

/-- For `1/2 ≤ λ` the sequence `x` is not square-summable. -/
theorem gx_sq_not_summable {l : ℝ} (h : 1 / 2 ≤ l) : ¬ Summable fun i => gx l i ^ 2 := fun hs =>
  x_sq_not_summable (hs.of_nonneg_of_le (fun i => sq_nonneg _) fun i =>
    pow_le_pow_left₀ (x_nonneg i)
      ((gx_half_eq i).symm.le.trans (gx_mono_param (by norm_num) h i)) 2)

/-! ### The matrix `M` -/

/-- The entries of `M` on and above the anti-diagonal are positive (paper Corollary
`closed-gen`). -/
theorem M_pos {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n i j : ℕ} (h : i + j < n) : 0 < M l n i j := by
  rw [M_closed l h0 h1 h]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hx := gx_pos l h0 (n - 1)
  have hy := gy_pos l h1 (n - 1 - (i + j))
  have h2 : 0 < (n : ℝ) - 1 + l := by linarith
  positivity

/-- The matrix `M` is symmetric. -/
lemma M_symm (l : ℝ) (n i j : ℕ) : M l n i j = M l n j i := by
  simp only [M, Nat.add_comm i j]

/-- **`‖M_n‖ = 1`** for every `0 < λ < 1` (paper Theorem `eig-gen`), attained at
`x / ‖x‖`. -/
theorem matNorm_M {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n : ℕ} (hn : 0 < n) :
    matNorm (fun i j : Fin n => M l n i j) = 1 ∧
      IsAttainedAt (fun i j : Fin n => M l n i j)
        (fun i => gx l i / √(∑' k : Fin n, gx l k ^ 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := matNorm_eq_of_eigenvector (B := fun i j : Fin n => M l n i j)
    (x := fun i : Fin n => gx l i) (θ := 1) (fun i j => M_symm l n i j)
    (fun i j => M_nonneg l h0 h1 n i j) (fun i => gx_pos l h0 i) (fun i => Summable.of_finite)
    (fun i => by
      rw [tsum_fintype, one_mul]
      have := eig l n i i.isLt
      rwa [Finset.sum_range] at this)
    Summable.of_finite
  exact_mod_cast h

/-! ### The ratio of Gamma functions -/

/-- `g(a) = Γ(a + λ) / Γ(a)` (paper Section 4). -/
noncomputable def gammaRatio (l a : ℝ) : ℝ := Real.Gamma (a + l) / Real.Gamma a

lemma gammaRatio_pos {l a : ℝ} (h0 : 0 < l) (ha : 0 < a) : 0 < gammaRatio l a :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos ha)

/-- `g` is nondecreasing on `(0, ∞)` (paper Lemma `gamma-tools` (i)). -/
theorem gammaRatio_monotoneOn {l : ℝ} (h0 : 0 < l) : MonotoneOn (gammaRatio l) (Set.Ioi 0) :=
  fun _ ha _ _ hab => g_mono l h0 ha hab

/-- Wendel's lower bound `(a + λ - 1)^λ ≤ g(a)` (paper Lemma `gamma-tools` (ii)); the
hypotheses hold for `a ≥ 1`. -/
theorem le_gammaRatio {l a : ℝ} (h0 : 0 < l) (h1 : l < 1) (ha : 1 < a + l) :
    (a + l - 1) ^ l ≤ gammaRatio l a := by
  rw [gammaRatio, le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith)), mul_comm]
  exact le_Gamma_add l h0 h1 ha

/-- Wendel's upper bound `g(a) ≤ a^λ` (paper Lemma `gamma-tools` (ii)). -/
theorem gammaRatio_le {l a : ℝ} (h0 : 0 < l) (h1 : l < 1) (ha : 0 < a) :
    gammaRatio l a ≤ a ^ l := by
  rw [gammaRatio, div_le_iff₀ (Real.Gamma_pos_of_pos ha), mul_comm]
  exact Gamma_add_le l h0 h1 ha

/-! ### The factor `R_n(k)` -/

/-- `R_n(k) = g(n) / g(n - k - λ)` (paper Theorem `dom-gen`). -/
noncomputable def domRatio (l : ℝ) (n k : ℕ) : ℝ :=
  gammaRatio l n / gammaRatio l ((n : ℝ) - k - l)

lemma domRatio_eq (l : ℝ) (n k : ℕ) : domRatio l n k =
    Real.Gamma ((n : ℝ) + l) / Real.Gamma n *
      (Real.Gamma ((n : ℝ) - k - l) / Real.Gamma ((n : ℝ) - k)) := by
  rw [domRatio, gammaRatio, gammaRatio, sub_add_cancel, div_div_eq_mul_div, mul_div_assoc]

/-- `M_n[i,j] = (sin(πλ)/π) R_n(k)/(k+λ)` for `k = i + j < n` (paper Theorem `dom-gen`). -/
theorem M_eq_domRatio {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n i j : ℕ} (h : i + j < n) :
    M l n i j = Real.sin (π * l) / π * (domRatio l n (i + j) / (((i + j : ℕ) : ℝ) + l)) := by
  rw [M_gamma l h0 h1 h, domRatio_eq]
  ring

lemma sub_sub_pos {l : ℝ} (h1 : l < 1) {n k : ℕ} (h : k < n) : 0 < (n : ℝ) - k - l := by
  have hn : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
  linarith

/-- `R_n(k) ≥ 1` (paper Theorem `dom-gen`). -/
theorem one_le_domRatio {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    1 ≤ domRatio l n k := by
  have hpos := sub_sub_pos h1 h
  have hk : (0 : ℝ) ≤ k := by positivity
  exact (one_le_div (gammaRatio_pos h0 hpos)).mpr (g_mono l h0 hpos (by linarith))

/-- `R_{n+1}(k) / R_n(k) = 1 - λ(k+λ)/(n(n-k))` (proof of paper Theorem `dom-gen`). -/
theorem domRatio_succ_div {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    domRatio l (n + 1) k / domRatio l n k = 1 - l * (k + l) / (n * ((n : ℝ) - k)) := by
  have hn : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ k := by positivity
  have hN : (0 : ℝ) < n := by linarith
  have e1 : Real.Gamma ((n : ℝ) + 1 + l) = (n + l) * Real.Gamma (n + l) := by
    rw [← Real.Gamma_add_one (by linarith)]
    congr 1
    ring
  have e2 : Real.Gamma ((n : ℝ) + 1) = n * Real.Gamma n := Real.Gamma_add_one hN.ne'
  have e3 : Real.Gamma ((n : ℝ) + 1 - k - l) = (n - k - l) * Real.Gamma (n - k - l) := by
    rw [← Real.Gamma_add_one (by linarith)]
    congr 1
    ring
  have e4 : Real.Gamma ((n : ℝ) + 1 - k) = (n - k) * Real.Gamma (n - k) := by
    rw [← Real.Gamma_add_one (by linarith)]
    congr 1
    ring
  have g1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < n + l by linarith)
  have g2 := Real.Gamma_pos_of_pos hN
  have g3 := Real.Gamma_pos_of_pos (show (0 : ℝ) < n - k - l by linarith)
  have g4 := Real.Gamma_pos_of_pos (show (0 : ℝ) < n - k by linarith)
  have hnk : (n : ℝ) - k ≠ 0 := by linarith
  have hnkl : (n : ℝ) - k - l ≠ 0 := by linarith
  simp only [domRatio_eq]
  push_cast
  rw [e1, e2, e3, e4]
  field_simp
  ring

/-- `R_n(k)` is strictly decreasing in `n` (paper Theorem `dom-gen`). -/
theorem domRatio_succ_lt {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    domRatio l (n + 1) k < domRatio l n k := by
  have hR : 0 < domRatio l n k := one_pos.trans_le (one_le_domRatio h0 h1 h)
  rw [← div_lt_one hR, domRatio_succ_div h0 h1 h]
  have hn : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ k := by positivity
  have hN : (0 : ℝ) < n := by linarith
  have hnk : (0 : ℝ) < (n : ℝ) - k := by linarith
  have : 0 < l * (k + l) / (n * ((n : ℝ) - k)) := by positivity
  linarith

/-- `R_n(k) ≤ (n/(n-k-1))^λ` for `k ≤ n - 2` (paper Theorem `dom-gen`). -/
theorem domRatio_le {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k + 2 ≤ n) :
    domRatio l n k ≤ ((n : ℝ) / ((n : ℝ) - k - 1)) ^ l := by
  have hn : (k : ℝ) + 2 ≤ n := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ k := by positivity
  have hg : ((n : ℝ) - k - 1) ^ l ≤ gammaRatio l ((n : ℝ) - k - l) := by
    have := le_gammaRatio (a := (n : ℝ) - k - l) h0 h1 (by linarith)
    simpa using this
  rw [domRatio, Real.div_rpow (by linarith) (by linarith)]
  exact div_le_div₀ (Real.rpow_nonneg (by linarith) _) (gammaRatio_le h0 h1 (by linarith))
    (Real.rpow_pos_of_pos (by linarith) _) hg

/-- `R_n(k) → 1` (paper Theorem `dom-gen`). -/
theorem tendsto_domRatio {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) :
    Tendsto (fun n => domRatio l n k) atTop (𝓝 1) :=
  (Rn_tendsto l h0 h1 k (Nat.cast_nonneg k)).congr fun n => (domRatio_eq l n k).symm

/-- **Domination**, as displayed in the introduction:
`(sin(πλ)/π) T_{n,λ} ≤ M_n` entrywise. -/
theorem sin_div_pi_mul_T_le_M {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (n i j : ℕ) :
    Real.sin (π * l) / π * T l n i j ≤ M l n i j := by
  have hs := sin_pi_mul_pos l h0 h1
  refine (mul_le_mul_of_nonneg_left (T_le l h0 h1 n i j) (div_pos hs Real.pi_pos).le).trans
    (le_of_eq ?_)
  have := Real.pi_pos.ne'
  field_simp

/-! ### The norms -/

/-- **`‖T_{n,λ}‖ ≤ π csc(πλ)`** (paper Theorem `main`), in the norm of Section 2. -/
theorem matNorm_T_le {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (n : ℕ) :
    matNorm (fun i j : Fin n => T l n i j) ≤ ((π / Real.sin (π * l) : ℝ) : EReal) := by
  have hθ := theta_nonneg l h0 h1
  refine (matNorm_mono (B := fun i j : Fin n => π / Real.sin (π * l) * M l n i j)
    (fun i j => T_nonneg l h0 n i j) fun i j => T_le l h0 h1 n i j).trans ?_
  refine matNorm_le_of_subeigenvector (x := fun i : Fin n => gx l i)
    (fun i j => by rw [M_symm])
    (fun i j => mul_nonneg hθ (M_nonneg l h0 h1 n i j))
    (fun i => gx_pos l h0 i) (fun i => Summable.of_finite) fun i => ?_
  rw [tsum_fintype]
  have h := eig l n i i.isLt
  rw [Finset.sum_range] at h
  rw [← h, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)

/-- **`‖H_λ‖ ≤ π csc(πλ)`** for `0 < λ < 1` (paper Theorem `main`), in the norm of
Section 2. -/
theorem matNorm_hilbert_le {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    matNorm (hilbert l) ≤ ((π / Real.sin (π * l) : ℝ) : EReal) := by
  rw [matNorm_hilbert (finiteBound_schur l h0 h1), EReal.coe_le_coe_iff]
  exact opNorm_le (finiteBound_schur l h0 h1)

/-- `H_λ ≤ H_{1/2}` entrywise for `λ ≥ 1/2` (paper Theorem `main`). -/
theorem hilbert_le_hilbert_half {lam : ℝ} (h : 1 / 2 ≤ lam) (i j : ℕ) :
    hilbert lam i j ≤ hilbert (1 / 2) i j :=
  one_div_le_one_div_of_le (denom_pos (by norm_num) i j) (by linarith)

/-- `‖T_{n,λ}‖ ≤ ‖H_λ‖` for every `n` (paper, end of Section 4). -/
theorem matNorm_T_le_matNorm_hilbert {l : ℝ} (h0 : 0 < l) (n : ℕ) :
    matNorm (fun i j : Fin n => T l n i j) ≤ matNorm (hilbert l) := by
  refine (matNorm_mono (B := fun i j : Fin n => hilbert l (Fin.valEmbedding i)
    (Fin.valEmbedding j)) (fun i j => T_nonneg l h0 n i j) fun i j => ?_).trans
    (matNorm_comp_le Fin.valEmbedding (hilbert l))
  rw [T]
  split_ifs
  · exact le_rfl
  · exact (hilbert_pos h0 _ _).le

/-- `π csc(πλ)` is strictly decreasing on `(0, 1/2]` (paper, end of Section 4). -/
theorem csc_strictAntiOn :
    StrictAntiOn (fun l : ℝ => π / Real.sin (π * l)) (Set.Ioc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hp := Real.pi_pos
  have h1 : 0 < Real.sin (π * a) := sin_pi_mul_pos a ha.1 (by linarith [ha.2])
  have h2 : Real.sin (π * a) < Real.sin (π * b) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [ha.1]) (by nlinarith [hb.2])
      (mul_lt_mul_of_pos_left hab hp)
  exact div_lt_div_of_pos_left hp h1 h2

/-- `π csc(πλ) > π` for `1/2 < λ < 1` (paper Section 5, last remark). -/
theorem pi_lt_csc {l : ℝ} (h : 1 / 2 < l) (h1 : l < 1) : π < π / Real.sin (π * l) := by
  have hp := Real.pi_pos
  have hs := sin_pi_mul_pos l (by linarith) h1
  have hlt : Real.sin (π * l) < 1 := by
    rw [← Real.sin_pi_sub, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) le_rfl (by nlinarith)
  rw [lt_div_iff₀ hs]
  nlinarith

/-- The squared norm of the eigenvector blows up like `1/(π(1-2λ))` as `λ ↑ 1/2` (paper
Section 5, first remark). -/
theorem tendsto_mul_tsum_gx_sq :
    Tendsto (fun l : ℝ => π * (1 - 2 * l) * ∑' i, gx l i ^ 2) (𝓝[<] (1 / 2)) (𝓝 1) := by
  have hc : ContinuousAt (fun l : ℝ => π * (Real.Gamma (2 - 2 * l) / Real.Gamma (1 - l) ^ 2))
      (1 / 2) := by
    have h1 : ContinuousAt Real.Gamma (2 - 2 * (1 / 2)) :=
      (Real.differentiableAt_Gamma fun m => by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        norm_num
        linarith).continuousAt
    have h2 : ContinuousAt Real.Gamma (1 - 1 / 2) :=
      (Real.differentiableAt_Gamma fun m => by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        norm_num
        linarith).continuousAt
    have h3 : Real.Gamma (1 - 1 / 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have e1 : ContinuousAt (fun l : ℝ => Real.Gamma (2 - 2 * l)) (1 / 2) :=
      ContinuousAt.comp (f := fun l : ℝ => 2 - 2 * l) h1 (by fun_prop)
    have e2 : ContinuousAt (fun l : ℝ => Real.Gamma (1 - l)) (1 / 2) :=
      ContinuousAt.comp (f := fun l : ℝ => 1 - l) h2 (by fun_prop)
    exact continuousAt_const.mul (e1.div (e2.pow 2) h3)
  have hval : π * (Real.Gamma (2 - 2 * (1 / 2)) / Real.Gamma (1 - 1 / 2) ^ 2) = 1 := by
    rw [show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      Real.Gamma_one, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
    field_simp
  have h := hc.tendsto
  simp only [hval] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with l hl
  rw [(hasSum_gx_sq hl.1 hl.2).tsum_eq, show (2 : ℝ) - 2 * l = (1 - 2 * l) + 1 by ring,
    Real.Gamma_add_one (by linarith [hl.2])]
  ring

end HilbertPi.General
