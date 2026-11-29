/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.NotAttained

/-!
# The half-Hilbert matrix: strictness and the limit of the norm

Statements made in the text of the paper around Section 3 and in Section 6:

* `matNorm_comp_le` — a section of a matrix has at most its norm;
* `matNorm_signMatrix`, `signMatrix_first_row`, `landau_two` — the `2 × 2` example after
  Proposition `extremal`;
* `matNorm_T_lt_pi`, `tendsto_matNorm_T` — `‖T n‖ < π` for every `n`, and `‖T n‖ → π`;
* `matNorm_pi_mul_M` — `‖π M n‖ = π`;
* `matNorm_section_le_matNorm_T` — the sections of the Hilbert matrix.
-/

namespace HilbertPi

open Finset Filter Topology
open scoped Real

/-! ### Sections of a matrix -/

/-- The norm of a section (a principal submatrix) is at most the norm of the matrix. -/
theorem matNorm_comp_le {ι κ : Type*} (e : ι ↪ κ) (B : κ → κ → ℝ) :
    matNorm (fun i j => B (e i) (e j)) ≤ matNorm B := by
  have hnorm : ∀ w : ι →₀ ℝ, normSq (w.embDomain e) = normSq w := fun w => by
    rw [normSq, Finsupp.support_embDomain, Finset.sum_map, normSq]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.embDomain_apply_self]
  refine matNorm_le fun u v hu hv => ?_
  refine le_trans (le_of_eq ?_)
    (pairing_le_matNorm B (u := u.embDomain e) (v := v.embDomain e)
      ((hnorm u).trans hu) ((hnorm v).trans hv))
  simp only [pairing, Finsupp.support_embDomain, Finset.sum_map, Finsupp.embDomain_apply_self]

/-! ### The `2 × 2` example -/

/-- The matrix `(1/√2) (1 1; 1 -1)`. -/
noncomputable def signMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / √2) • !![1, 1; 1, -1]

/-- The `2 × 2` example has norm `1` (paper, after Proposition `extremal`). -/
theorem matNorm_signMatrix : matNorm (fun i j => signMatrix i j) = 1 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √2 := by positivity
  have hb : ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) signMatrix w‖ = ‖w‖ := by
    intro w
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [signMatrix, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination (-(w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2)) * hs
  have h1 : specNorm signMatrix = 1 := by
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [hb, one_mul]) ?_
    have h := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) signMatrix) (EuclideanSpace.single 0 1)
    rw [hb] at h
    simpa [specNorm] using h
  rw [matNorm_eq_specNorm (by norm_num) signMatrix, h1]
  rfl

/-- The first-row sum of the `2 × 2` example is `√2`. -/
theorem signMatrix_first_row : ∑ j, signMatrix 0 j = √2 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  simp only [signMatrix, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  linear_combination -hs

/-- The bound of Proposition `extremal` for `n = 2` is `5/4`, which is below `√2`. -/
theorem landau_two : ∑ m ∈ range 2, x m ^ 2 = 5 / 4 ∧ (5 / 4 : ℝ) < √2 :=
  ⟨by norm_num [Finset.sum_range_succ, x, Nat.centralBinom, Nat.choose],
    Real.lt_sqrt_of_sq_lt (by norm_num)⟩

/-! ### `‖π M n‖ = π` -/

/-- `‖π M n‖ = π` for every `n ≥ 1` (paper Section 6). -/
theorem matNorm_pi_mul_M {n : ℕ} (hn : 0 < n) :
    matNorm (fun i j : Fin n => π * M n i j) = ((π : ℝ) : EReal) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (matNorm_eq_of_eigenvector (x := fun i : Fin n => x i)
    (fun i j => by simp only [M, Nat.add_comm (i : ℕ) j])
    (fun i j => mul_nonneg Real.pi_pos.le (M_nonneg n i j)) (fun i => x_pos i)
    (fun i => Summable.of_finite) (fun i => ?_) Summable.of_finite).1
  rw [tsum_fintype]
  have h := eig n i i.isLt
  rw [Finset.sum_range] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### `‖T n‖ < π` -/

lemma one_div_pi_lt_u (m : ℕ) : 1 / π < u m := (one_div_pi_le_u (m + 1)).trans_lt (u_succ_lt m)

/-- The domination is strict on and above the anti-diagonal. -/
lemma T_lt_pi_mul_M {n i j : ℕ} (h : i + j < n) : T n i j < π * M n i j := by
  have hπ := Real.pi_pos
  have hsq := M_sq_eq h
  have hn : (i : ℝ) + j + 1 ≤ n := by exact_mod_cast h
  have hij : (0 : ℝ) ≤ (i : ℝ) + j := by positivity
  have hK : (0 : ℝ) < (i : ℝ) + j + 1 / 2 := by linarith
  have hq : (0 : ℝ) < 2 * ((n : ℝ) - 1 - (i + j)) + 1 := by linarith
  have hu := one_div_pi_lt_u (n - 1)
  have hu' := one_div_pi_lt_u (n - 1 - (i + j))
  have h0 : (0 : ℝ) < 1 / π := by positivity
  have huu : 1 / π * (1 / π) < u (n - 1) * u (n - 1 - (i + j)) :=
    mul_lt_mul'' hu hu' h0.le h0.le
  have hMK : 0 ≤ M n i j * ((i : ℝ) + j + 1 / 2) := mul_nonneg (M_nonneg n i j) hK.le
  have hlt : (1 / π) ^ 2 < (M n i j * ((i : ℝ) + j + 1 / 2)) ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ hq.le
    calc (1 / π) ^ 2 * (2 * ((n : ℝ) - 1 - (i + j)) + 1)
        ≤ (1 / π) ^ 2 * (2 * (n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ < u (n - 1) * u (n - 1 - (i + j)) * (2 * (n : ℝ) - 1) := by
          rw [sq]
          exact mul_lt_mul_of_pos_right huu (by linarith)
      _ = (M n i j * ((i : ℝ) + j + 1 / 2)) ^ 2 * (2 * ((n : ℝ) - 1 - (i + j)) + 1) := by
          rw [← hsq]; ring
  have hlt' := lt_of_pow_lt_pow_left₀ 2 hMK hlt
  simp only [T, h, ↓reduceIte]
  rw [div_lt_iff₀ hK]
  rw [div_lt_iff₀ hπ] at hlt'
  linarith

/-- **`‖T n‖ < π`** for every `n` (paper, end of Section 3). -/
theorem matNorm_T_lt_pi (n : ℕ) : matNorm (fun i j : Fin n => T n i j) < ((π : ℝ) : EReal) := by
  have hπ := Real.pi_pos
  set r : Fin n → ℝ := fun i => (∑ j : Fin n, T n i j * x j) / x i with hr
  have hrlt : ∀ i, r i < π := by
    intro i
    rw [hr]
    simp only
    rw [div_lt_iff₀ (x_pos i)]
    have h := eig n i i.isLt
    rw [Finset.sum_range] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨⟨0, i.pos⟩, Finset.mem_univ _, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (T_le_pi_mul_M n i j) (x_nonneg j)
    · rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (T_lt_pi_mul_M (by simp)) (x_pos _)
  have hbound : ∀ θ : ℝ, (∀ i, r i ≤ θ) →
      matNorm (fun i j : Fin n => T n i j) ≤ (θ : EReal) := fun θ hθ =>
    matNorm_le_of_subeigenvector (x := fun i : Fin n => x i) (fun i j => T_symm n i j)
      (fun i j => T_nonneg n i j) (fun i => x_pos i) (fun i => Summable.of_finite) fun i => by
        rw [tsum_fintype]
        exact (div_le_iff₀ (x_pos i)).mp (hθ i)
  rcases isEmpty_or_nonempty (Fin n) with he | hne
  · exact (hbound 0 fun i => he.elim i).trans_lt (by exact_mod_cast hπ)
  · obtain ⟨k, hk⟩ := Finite.exists_max r
    exact (hbound (r k) hk).trans_lt (by exact_mod_cast hrlt k)

/-! ### `‖T n‖ → π` -/

/-- The form of `T n` at `x`: `∑_{k<n} 1/(k + 1/2)` is at most `‖T n‖ ∑_{m<n} x_m²`. -/
lemma sum_inv_div_landau_le {n : ℕ} (hn : 0 < n) :
    (((∑ k ∈ range n, 1 / ((k : ℝ) + 1 / 2)) / landau n : ℝ) : EReal)
      ≤ matNorm (fun i j : Fin n => T n i j) := by
  have hL : 0 < landau n :=
    Finset.sum_pos (fun m _ => pow_pos (x_pos m) 2) ⟨0, Finset.mem_range.mpr hn⟩
  refine EReal.le_of_forall_lt_iff_le.mp fun D hD => ?_
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hL]
  have h := sum_sum_le hD.le Finset.univ Finset.univ (fun i : Fin n => x i) (fun i => x i)
  have hl : ∑ i : Fin n, x i ^ 2 = landau n := (Finset.sum_range fun m => x m ^ 2).symm
  rw [hl, mul_assoc, Real.mul_self_sqrt hL.le] at h
  refine le_trans (le_of_eq ?_) h
  rw [← sum_upper n fun k => 1 / ((k : ℝ) + 1 / 2), Finset.sum_filter, Finset.sum_product,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T]
  split_ifs
  · push_cast; ring
  · ring

/-- **`‖T n‖ → π`** (paper, end of Section 3: "with equality only in the limit"). -/
theorem tendsto_matNorm_T :
    Tendsto (fun n => matNorm (fun i j : Fin n => T n i j)) atTop (𝓝 ((π : ℝ) : EReal)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hharm : Tendsto (fun n : ℕ => (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
    have h2 := (Real.tendsto_harmonic_sub_log.div_atTop hlog).add_const 1
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => (harmonic n : ℝ) / landau n) atTop (𝓝 π) := by
    have h := hharm.div tendsto_landau_div_log (by positivity)
    rw [one_div_one_div] at h
    refine h.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((continuous_coe_real_ereal.tendsto π).comp hlim) tendsto_const_nhds ?_
    (Eventually.of_forall fun n => matNorm_T_le n)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans ?_ (sum_inv_div_landau_le hn)
  have hL : 0 ≤ landau n := Finset.sum_nonneg fun m _ => sq_nonneg _
  rw [Function.comp_apply, EReal.coe_le_coe_iff]
  refine div_le_div_of_nonneg_right ?_ hL
  rw [harmonic]
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ### Sections of the Hilbert matrix -/

/-- `‖G_⌈n/2⌉‖ ≤ ‖T n‖`, where `G_m` is the `m × m` section of the Hilbert matrix
(paper Section 6). -/
theorem matNorm_section_le_matNorm_T (n : ℕ) :
    matNorm (fun i j : Fin ((n + 1) / 2) => hilbert 1 i j)
      ≤ matNorm (fun i j : Fin n => T n i j) := by
  have hle : (n + 1) / 2 ≤ n := by omega
  refine (matNorm_mono (B := fun i j => T n (Fin.castLE hle i) (Fin.castLE hle j))
    (fun i j => (hilbert_pos one_pos i j).le) fun i j => ?_).trans
    (matNorm_comp_le (Fin.castLEEmb hle) fun i j : Fin n => T n i j)
  have hij : (i : ℕ) + j < n := by omega
  simp only [T, hilbert, Fin.val_castLE, hij, ↓reduceIte]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end HilbertPi
