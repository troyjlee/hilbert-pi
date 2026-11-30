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
* `matNorm_T_le`, `matNorm_hilbert_le`, `hilbert_le_hilbert_half` — Theorem `main`, in the
  norm of Section 2;
* the facts about `x`, `y` and `π csc(πλ)` stated in the text.
-/

namespace HilbertPi.General

open Finset Filter Topology
open scoped Real

/-! ### The two sequences -/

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

/-! ### Domination -/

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
