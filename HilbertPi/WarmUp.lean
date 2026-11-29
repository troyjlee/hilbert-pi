/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.Domination
import HilbertPi.Extremal
import HilbertPi.MatrixNorm
import HilbertPi.General.OpNorm
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Paper Sections 2 and 3 as printed

The statements of the paper's Section 3 that the other files prove in a weaker or
different form, and the agreement of the three norms used in this library:

* `matNorm_eq_specNorm` — for an `n × n` matrix the norm of Section 2 is Mathlib's
  operator norm on Euclidean space;
* `isGreatest_abs_eigenvalue` — for a symmetric matrix it is the largest absolute
  value of an eigenvalue;
* `matNorm_hilbert` — for `H_λ` it is `opNorm λ`;
* `x_eq_prod`, `x_strictAnti`, `conv_centralBinom`, `M_pos`, `wallis`,
  `one_div_pi_mul_T_le_M` — the displayed forms of the sequence, the convolution
  identity, the closed form, the Wallis lemma and the domination theorem;
* `matNorm_M` — paper Theorem 4, `‖M n‖ = 1`, by Lemma 2 and attained at `x / ‖x‖`;
* `matNorm_T_le` — `‖T n‖ ≤ π`, by Lemma 1;
* `tendsto_landau_div_log` — the first-row sum of `M n` is asymptotic to
  `(1/π) log n`.
-/

namespace HilbertPi

open Finset Filter Topology
open scoped Real RealInnerProductSpace

/-! ### The norm of a finite matrix -/

/-- `⟨u, B v⟩` as an inner product on Euclidean space. -/
lemma inner_toEuclideanCLM_eq_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B (WithLp.toLp 2 v)⟫
      = ∑ i, ∑ j, u i * B i j * v j := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- For an `n × n` matrix, the norm of paper Section 2 is the operator norm on
Euclidean space. -/
theorem matNorm_eq_specNorm {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ) :
    matNorm (fun i j => B i j) = ((specNorm B : ℝ) : EReal) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B with hL
  have hunit : ∀ u : Fin n →₀ ℝ, normSq u = 1 → ‖WithLp.toLp 2 (u : Fin n → ℝ)‖ = 1 := by
    intro u hu
    rw [normSq_eq_sum (Finset.subset_univ _)] at hu
    rw [EuclideanSpace.norm_eq]
    simp [hu]
  refine le_antisymm (matNorm_le fun u v hu hv => ?_) ?_
  · rw [EReal.coe_le_coe_iff, pairing_eq_sum (Finset.subset_univ _) (Finset.subset_univ _),
      ← inner_toEuclideanCLM_eq_sum]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hunit u hu, one_mul]
    exact (L.le_opNorm _).trans (by rw [hunit v hv, mul_one, specNorm])
  · refine EReal.le_of_forall_lt_iff_le.mp fun D hD => ?_
    rw [EReal.coe_le_coe_iff]
    have hD0 : 0 ≤ D := bound_nonneg hD.le
    refine ContinuousLinearMap.opNorm_le_bound _ hD0 fun w => ?_
    have h := sum_sum_le hD.le Finset.univ Finset.univ (L w) w
    have hw : ∀ z : EuclideanSpace ℝ (Fin n), Real.sqrt (∑ i, z i ^ 2) = ‖z‖ := fun z => by
      rw [EuclideanSpace.norm_eq]
      simp
    have hin : ∑ i, ∑ j, (L w) i * B i j * w j = ‖L w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (inner_toEuclideanCLM_eq_sum B (WithLp.ofLp (L w)) (WithLp.ofLp w)).symm
    rw [hw, hw] at h
    have h2 : ‖L w‖ ^ 2 ≤ D * ‖L w‖ * ‖w‖ := by rw [← hin]; exact h
    rcases (norm_nonneg (L w)).eq_or_lt with h0 | hpos
    · rw [← hL, ← h0]; exact mul_nonneg hD0 (norm_nonneg w)
    · refine le_of_mul_le_mul_left ?_ hpos
      calc ‖L w‖ * ‖L w‖ = ‖L w‖ ^ 2 := by ring
        _ ≤ D * ‖L w‖ * ‖w‖ := h2
        _ = ‖L w‖ * (D * ‖w‖) := by ring

/-- For a symmetric `n × n` matrix the norm is the largest absolute value of an
eigenvalue (paper Section 2). -/
theorem isGreatest_abs_eigenvalue {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) :
    IsGreatest {r : ℝ | ∃ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' B) μ ∧ r = |μ|}
      (specNorm B) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB
  set L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B with hL
  have hub : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' B) μ → |μ| ≤ specNorm B := by
    intro μ hμ
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hBw : B.mulVec w = μ • w := by
      have := hw.apply_eq_smul
      rwa [Matrix.toLin'_apply] at this
    have hLw : L (WithLp.toLp 2 w) = μ • WithLp.toLp 2 w := by
      rw [hL, Matrix.toEuclideanCLM_toLp, hBw]
      rfl
    have hw0 : 0 < ‖WithLp.toLp 2 w‖ := by
      rw [norm_pos_iff]
      intro h
      exact hw.2 (by simpa using congrArg WithLp.ofLp h)
    have h := L.le_opNorm (WithLp.toLp 2 w)
    rw [hLw, norm_smul, Real.norm_eq_abs] at h
    exact le_of_mul_le_mul_right h hw0
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => |hH.eigenvalues i|
  have hev : Module.End.HasEigenvalue (Matrix.toLin' B) (hH.eigenvalues k) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := WithLp.ofLp (hH.eigenvectorBasis k)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hH.mulVec_eigenvectorBasis k
    · intro h0
      have h1 := hH.eigenvectorBasis.orthonormal.ne_zero k
      exact h1 (by ext i; exact congrFun h0 i)
  have hle : specNorm B ≤ |hH.eigenvalues k| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun w => ?_
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) two_ne_zero).mp ?_
    have hcoef : ∀ i, ⟪hH.eigenvectorBasis i, L w⟫
        = hH.eigenvalues i * ⟪hH.eigenvectorBasis i, w⟫ := by
      intro i
      have h1 : ⟪hH.eigenvectorBasis i, L w⟫ = ⟪L (hH.eigenvectorBasis i), w⟫ := by
        have h2 := inner_toEuclideanCLM_eq_sum B (WithLp.ofLp (hH.eigenvectorBasis i))
          (WithLp.ofLp w)
        have h3 := inner_toEuclideanCLM_eq_sum B (WithLp.ofLp w)
          (WithLp.ofLp (hH.eigenvectorBasis i))
        rw [real_inner_comm] at h3
        refine h2.trans (Eq.trans ?_ h3.symm)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hB.apply a b]
        ring
      have h4 : L (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
        ext a
        exact congrFun (hH.mulVec_eigenvectorBasis i) a
      rw [h1, h4, real_inner_smul_left]
    have hpars : ∀ z : EuclideanSpace ℝ (Fin n),
        ‖z‖ ^ 2 = ∑ i, ⟪hH.eigenvectorBasis i, z⟫ ^ 2 := fun z => by
      rw [← hH.eigenvectorBasis.sum_sq_norm_inner_right z]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [mul_pow, hpars (L w), hpars w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoef i, mul_pow, ← sq_abs (hH.eigenvalues i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hk i) 2) (sq_nonneg _)
  refine ⟨⟨hH.eigenvalues k, hev, le_antisymm hle (hub _ hev)⟩, ?_⟩
  rintro r ⟨μ, hμ, rfl⟩
  exact hub μ hμ

/-! ### The norm of the generalized Hilbert matrix -/

/-- The generalized Hilbert matrix `H_λ[i,j] = 1 / (i + j + λ)`. -/
noncomputable def hilbert (lam : ℝ) (i j : ℕ) : ℝ := 1 / ((i : ℝ) + (j : ℝ) + lam)

/-- For `H_λ` the norm of paper Section 2 is `opNorm λ`. -/
theorem matNorm_hilbert {lam C : ℝ} (hfin : General.FiniteBound lam C) :
    matNorm (hilbert lam) = ((General.opNorm lam : ℝ) : EReal) := by
  have hterm : ∀ (N : ℕ) (u v : ℕ → ℝ),
      ∑ i ∈ range N, ∑ j ∈ range N, u i * hilbert lam i j * v j
        = ∑ i ∈ range N, ∑ j ∈ range N, u i * v j / ((i : ℝ) + (j : ℝ) + lam) := fun N u v =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hilbert]; ring
  refine le_antisymm (matNorm_le fun u v hu hv => ?_) ?_
  · rw [EReal.coe_le_coe_iff]
    obtain ⟨N, hN⟩ := (u.support ∪ v.support).exists_nat_subset_range
    have hsu : u.support ⊆ range N := Finset.subset_union_left.trans hN
    have hsv : v.support ⊆ range N := Finset.subset_union_right.trans hN
    refine le_csSup (General.bddAbove_bilinValues hfin) ⟨N, u, v, ?_, ?_, ?_⟩
    · rw [← normSq_eq_sum hsu, hu]
    · rw [← normSq_eq_sum hsv, hv]
    · rw [pairing_eq_sum hsu hsv, hterm]
  · refine EReal.le_of_forall_lt_iff_le.mp fun D hD => ?_
    rw [EReal.coe_le_coe_iff]
    refine csSup_le (General.bilinValues_nonempty lam) ?_
    rintro c ⟨N, u, v, hu, hv, rfl⟩
    have h := sum_sum_le hD.le (range N) (range N) u v
    rwa [hterm, hu, hv, Real.sqrt_one, mul_one, mul_one] at h

/-- `‖H_λ‖ = π` for `λ ≥ 1/2`, in the norm of paper Section 2. -/
theorem matNorm_hilbert_eq_pi {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    matNorm (hilbert lam) = ((π : ℝ) : EReal) := by
  rw [matNorm_hilbert (General.finiteBound_pi hlam), General.opNorm_eq_pi hlam]

/-! ### The sequence `x` and the convolution identity -/

/-- `x i = ∏_{k=1}^{i} (2k - 1) / (2k)`. -/
lemma x_eq_prod (i : ℕ) : x i = ∏ k ∈ Icc 1 i, (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
  induction i with
  | zero => simp [x_zero]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, x_succ]
    push_cast
    congr 2 <;> ring

lemma x_succ_lt (i : ℕ) : x (i + 1) < x i := by
  have h := x_sub_x_succ i
  have hpos : 0 < x i / (2 * (i : ℝ) + 2) := div_pos (x_pos i) (by positivity)
  linarith

/-- The sequence `x` is strictly decreasing. -/
lemma x_strictAnti : StrictAnti x := strictAnti_nat_of_succ_lt x_succ_lt

/-- The convolution identity in integers (paper Proposition 3):
`∑ C(2i,i) C(2(m-i),m-i) = 4^m`. -/
theorem conv_centralBinom (m : ℕ) :
    ∑ i ∈ range (m + 1), Nat.centralBinom i * Nat.centralBinom (m - i) = 4 ^ m := by
  have h := conv m
  have h1 : ∀ i ∈ range (m + 1), x i * x (m - i)
      = ((Nat.centralBinom i * Nat.centralBinom (m - i) : ℕ) : ℝ) / 4 ^ m := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (4 : ℝ) ^ m = 4 ^ i * 4 ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [x, x, div_mul_div_comm, hpow]
    push_cast
    rfl
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, div_eq_one_iff_eq (by positivity)] at h
  exact_mod_cast h

/-! ### The matrix `M n` -/

/-- The entries of `M n` on and above the anti-diagonal are positive (paper
Corollary 7). -/
lemma M_pos {n i j : ℕ} (h : i + j < n) : 0 < M n i j := by
  rw [M_closed h]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h3 := x_pos (n - 1)
  have h4 := x_pos (n - 1 - (i + j))
  positivity

/-- **`‖M n‖ = 1`** (paper Theorem 4) in the norm of paper Section 2, by Lemma 2,
and attained at `x / ‖x‖`. -/
theorem matNorm_M {n : ℕ} (hn : 0 < n) :
    matNorm (fun i j : Fin n => M n i j) = 1 ∧
      IsAttainedAt (fun i j : Fin n => M n i j)
        (fun i => x i / Real.sqrt (∑' k : Fin n, x k ^ 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := matNorm_eq_of_eigenvector (B := fun i j : Fin n => M n i j)
    (x := fun i : Fin n => x i) (θ := 1)
    (fun i j => by simp only [M, Nat.add_comm (i : ℕ) j]) (fun i j => M_nonneg n i j)
    (fun i => x_pos i) (fun i => Summable.of_finite)
    (fun i => by
      rw [tsum_fintype, one_mul]
      have := eig n i i.isLt
      rwa [Finset.sum_range] at this)
    Summable.of_finite
  exact_mod_cast h

/-! ### Wallis and domination -/

lemma u_succ_lt (m : ℕ) : u (m + 1) < u m := by
  have h1 : u (m + 1) * (2 * (m : ℝ) + 2) ^ 2
      = u m * ((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 1)) := by
    unfold u
    rw [x_succ m]
    push_cast
    field_simp
    ring
  have h2 : 0 < u m := u_pos m
  have h3 : (0 : ℝ) < (2 * (m : ℝ) + 2) ^ 2 := by positivity
  by_contra hcon
  have h4 := mul_le_mul_of_nonneg_right (not_lt.mp hcon) h3.le
  rw [h1] at h4
  nlinarith

/-- **Wallis** (paper Lemma 8): the sequence `u m = (m + 1/2) x_m²` is strictly
decreasing and converges to `1/π`; in particular `u m ≥ 1/π`. -/
theorem wallis :
    StrictAnti u ∧ Tendsto u atTop (𝓝 (1 / π)) ∧ ∀ m, 1 / π ≤ u m :=
  ⟨strictAnti_nat_of_succ_lt u_succ_lt, General.tendsto_wallis_u, one_div_pi_le_u⟩

/-- **Domination** (paper Theorem 9), as displayed: `(1/π) T n ≤ M n` entrywise. -/
theorem one_div_pi_mul_T_le_M (n i j : ℕ) : 1 / π * T n i j ≤ M n i j := by
  have h := T_le_pi_mul_M n i j
  have hπ := Real.pi_pos
  rw [one_div, inv_mul_le_iff₀ hπ]
  exact h

/-- **`‖T n‖ ≤ π`** (paper Corollary 10) in the norm of paper Section 2, by Lemma 1
and the eigenvector of `M n`. -/
theorem matNorm_T_le (n : ℕ) : matNorm (fun i j : Fin n => T n i j) ≤ ((π : ℝ) : EReal) := by
  refine (matNorm_mono (B := fun i j : Fin n => π * M n i j) (fun i j => T_nonneg n i j)
    fun i j => T_le_pi_mul_M n i j).trans ?_
  refine matNorm_le_of_subeigenvector (x := fun i : Fin n => x i)
    (fun i j => by simp only [M, Nat.add_comm (i : ℕ) j])
    (fun i j => mul_nonneg Real.pi_pos.le (M_nonneg n i j)) (fun i => x_pos i)
    (fun i => Summable.of_finite) fun i => ?_
  rw [tsum_fintype]
  have h := eig n i i.isLt
  rw [Finset.sum_range] at h
  rw [← h, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)

/-! ### Landau's constants -/

/-- The first-row sum of `M n` grows like `(1/π) log n` (paper, after Proposition
`prop:extremal`). -/
theorem tendsto_landau_div_log :
    Tendsto (fun n : ℕ => landau n / Real.log n) atTop (𝓝 (1 / π)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set g : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hg
  set f : ℕ → ℝ := fun m => x m ^ 2 - 1 / π * g m with hf
  have hgpos : ∀ m, 0 < g m := fun m => by rw [hg]; positivity
  have hG : Tendsto (fun n => ∑ m ∈ range n, g m) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  -- the sum of `g` is asymptotic to `log n`
  have hharm : Tendsto (fun n : ℕ => (∑ m ∈ range n, g m) / Real.log n) atTop (𝓝 1) := by
    have h1 : ∀ n : ℕ, ∑ m ∈ range n, g m = (harmonic n : ℝ) := fun n => by
      rw [harmonic]
      push_cast
      exact Finset.sum_congr rfl fun m _ => by rw [hg]; simp
    have h2 := Real.tendsto_harmonic_sub_log.div_atTop hlog
    have h3 : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) / Real.log n + 1) atTop
        (𝓝 (0 + 1)) := h2.add_const 1
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [h1]
    field_simp
    ring
  -- the remainder is `o(g)`, hence its sum is `o(∑ g)`
  have hfo : f =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto fun m h => absurd h (hgpos m).ne']
    have h1 : Tendsto (fun m : ℕ => u m * (1 + 1 / 2 * (1 / ((m : ℝ) + 1 / 2))) - 1 / π) atTop
        (𝓝 (1 / π * (1 + 1 / 2 * 0) - 1 / π)) := by
      have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1 / 2)) atTop (𝓝 0) := by
        refine Tendsto.div_atTop tendsto_const_nhds ?_
        exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact (General.tendsto_wallis_u.mul ((h2.const_mul _).const_add 1)).sub_const _
    have h3 : 1 / π * (1 + 1 / 2 * 0) - 1 / π = (0 : ℝ) := by ring
    rw [h3] at h1
    refine h1.congr fun m => ?_
    simp only [hf, hg, u]
    have h4 : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
    have h5 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hsum := hfo.sum_range (fun m => (hgpos m).le) hG
  have hlim : Tendsto (fun n => (∑ m ∈ range n, f m) / ∑ m ∈ range n, g m) atTop (𝓝 0) :=
    hsum.tendsto_div_nhds_zero
  have hprod := (hlim.add_const (1 / π)).mul hharm
  rw [zero_add, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hG.eventually_gt_atTop 0] with n hn
  have hsplit : ∑ m ∈ range n, f m = landau n - 1 / π * ∑ m ∈ range n, g m := by
    rw [hf, Finset.sum_sub_distrib, ← Finset.mul_sum, landau]
  rw [hsplit]
  field_simp
  ring

end HilbertPi
