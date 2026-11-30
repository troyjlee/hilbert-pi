/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi

/-!
# The article's statements, as printed

Every clause of every lemma, proposition, theorem and corollary of *A Combinatorial Proof of
Hilbert's Inequality* (`monthly.tex`), restated in the article's form and proved from the
library in a few lines: `S4b` is the second clause of result 4. The `def_*` theorems show that
the library's definitions are the article's formulas, and the `D` theorems are claims that the
article makes in its text, displays and proofs. The last command checks that everything here
uses only the standard axioms.

Not here: cited history, numerical tables, and the discussion of Landau's theorem.
-/

open HilbertPi Finset Filter Topology
open scoped Real ENNReal

namespace PaperCheck

/-! ## Definitions -/

-- x_i = binom(2i,i) / 4^i
theorem def_x (i : ℕ) : x i = ((2 * i).choose i : ℝ) / 4 ^ i := rfl

-- (eq:An-half): A_n(k) = sum over t >= 0 with t + k <= n - 1 of x_t x_{t+k}
theorem def_A (n k : ℕ) : A n k = ∑ t ∈ (range n).filter (fun t => t + k < n), x t * x (t + k) := by
  rw [A]; congr 1; ext t; simp; omega

-- (eq:Mn-def)
theorem def_M (n i j : ℕ) : M n i j = A n (i + j) - A n (i + j + 1) := rfl

-- (cor:half-norm): T_n has entries 1/(i+j+1/2) for i+j <= n-1, and 0 otherwise
theorem def_T (n i j : ℕ) :
    T n i j = if i + j < n then 1 / ((i : ℝ) + j + 1 / 2) else 0 := rfl

-- H_λ[i,j] = 1/(i+j+λ)
theorem def_H (lam : ℝ) (i j : ℕ) : hilbert lam i j = 1 / ((i : ℝ) + j + lam) := rfl

-- ‖A‖ = sup ⟨u, Av⟩ over finitely supported u, v with ‖u‖ = ‖v‖ = 1
theorem def_norm {ι : Type*} (B : ι → ι → ℝ) : matNorm B =
    sSup {c : EReal | ∃ u v : ι →₀ ℝ, ∑ i ∈ u.support, u i ^ 2 = 1 ∧
      ∑ i ∈ v.support, v i ^ 2 = 1 ∧
      c = ((∑ i ∈ u.support, ∑ j ∈ v.support, u i * B i j * v j : ℝ) : EReal)} := rfl

-- attained at w: w is a unit vector of ℓ² and ⟨w, Aw⟩ = ‖A‖
theorem def_attained {ι : Type*} (B : ι → ι → ℝ) (w : ι → ℝ) : IsAttainedAt B w ↔
    (Summable (fun i => w i ^ 2) ∧ ∑' i, w i ^ 2 = 1) ∧
      ((∑' i, w i * ∑' j, B i j * w j : ℝ) : EReal) = matNorm B := Iff.rfl

-- x_i = Π_{t=1}^i (1 - (1-λ)/t),  y_i = Π_{t=1}^i (1 - λ/t)
theorem def_gx (l : ℝ) (i : ℕ) : General.gx l i = ∏ t ∈ Icc 1 i, (1 - (1 - l) / (t : ℝ)) := by
  induction i with
  | zero => simp [General.gx_zero]
  | succ i ih =>
    rw [General.gx_succ, ih, Finset.prod_Icc_succ_top (by omega)]
    push_cast
    congr 1
    field_simp
    ring
theorem def_gy (l : ℝ) (i : ℕ) : General.gy l i = ∏ t ∈ Icc 1 i, (1 - l / (t : ℝ)) := by
  induction i with
  | zero => simp [General.gy_zero]
  | succ i ih =>
    rw [General.gy_succ, ih, Finset.prod_Icc_succ_top (by omega)]
    push_cast
    congr 1
    field_simp

-- A_n(k) = sum over t >= 0 with t + k <= n - 1 of y_t x_{t+k};  M_n[i,j] = A_n(i+j) - A_n(i+j+1)
theorem def_gA (l : ℝ) (n k : ℕ) : General.A l n k =
    ∑ t ∈ (range n).filter (fun t => t + k < n), General.gy l t * General.gx l (t + k) := by
  rw [General.A]; congr 1; ext t; simp; omega
theorem def_gM (l : ℝ) (n i j : ℕ) :
    General.M l n i j = General.A l n (i + j) - General.A l n (i + j + 1) := rfl

-- (thm:main): T_{n,λ} has entries 1/(i+j+λ) for i+j <= n-1 and 0 otherwise
theorem def_gT (l : ℝ) (n i j : ℕ) :
    General.T l n i j = if i + j < n then 1 / ((i : ℝ) + j + l) else 0 := rfl

-- g(a) = Γ(a+λ)/Γ(a)
theorem def_g (l a : ℝ) : General.gammaRatio l a = Real.Gamma (a + l) / Real.Gamma a := rfl

-- (thm:dom-gen) R_n(k) = Π_{t=n-k}^{n-1} (1 - λ/t)⁻¹ Π_{t≥n} (1 - λ²/t²)⁻¹; the last product
-- converges (`def_R'`), so `tprod` is not a junk value
theorem def_R (l : ℝ) (n k : ℕ) : General.domRatio l n k
    = (∏ t ∈ Ico (n - k) n, (1 - l / (t : ℝ))⁻¹) *
      ∏' t : ℕ, (1 - l ^ 2 / ((n : ℝ) + t) ^ 2)⁻¹ := rfl
theorem def_R' {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n : ℕ} (hn : 1 ≤ n) :
    Multipliable fun t : ℕ => (1 - l ^ 2 / ((n : ℝ) + t) ^ 2)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (General.hasProd_euler_tail_inv h0 h1 m).multipliable
-- u_m = (m+λ) x_m y_m
theorem def_gu (l : ℝ) (m : ℕ) : General.gu l m = (m + l) * General.gx l m * General.gy l m := rfl

-- (lem:wallis) u_m = (m+1/2) x_m²
theorem def_u (m : ℕ) : u m = ((m : ℝ) + 1 / 2) * x m ^ 2 := rfl

-- the 2 × 2 matrix (1/√2) (1 1; 1 -1)
theorem def_signMatrix : signMatrix = !![1 / √2, 1 / √2; 1 / √2, -(1 / √2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signMatrix]

/-! ## Section 2 -/

-- S1 lem:dom: "If 0 ≤ A ≤ B entrywise, then ‖A‖ ≤ ‖B‖"
theorem S1 {ι : Type*} (B C : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ B i j) (h : ∀ i j, B i j ≤ C i j) :
    matNorm B ≤ matNorm C := matNorm_mono h0 h

-- S2a lem:schur: B symmetric, nonnegative, x > 0, Σ_j B[i,j] x_j ≤ θ x_i ⟹ ‖B‖ ≤ θ
-- (the series has nonnegative terms, so writing "≤ θ x_i" includes convergence)
theorem S2a {ι : Type*} (B : ι → ι → ℝ) (x : ι → ℝ) (θ : ℝ) (hs : ∀ i j, B i j = B j i)
    (h0 : ∀ i j, 0 ≤ B i j) (hx : ∀ i, 0 < x i) (hc : ∀ i, Summable fun j => B i j * x j)
    (h : ∀ i, ∑' j, B i j * x j ≤ θ * x i) : matNorm B ≤ θ :=
  matNorm_le_of_subeigenvector hs h0 hx hc h

-- S2b lem:schur: "If moreover Σ_j B[i,j]x_j = θ x_i and ‖x‖ < ∞, then ‖B‖ = θ"
theorem S2b {ι : Type*} [Nonempty ι] (B : ι → ι → ℝ) (x : ι → ℝ) (θ : ℝ)
    (hs : ∀ i j, B i j = B j i) (h0 : ∀ i j, 0 ≤ B i j) (hx : ∀ i, 0 < x i)
    (hc : ∀ i, Summable fun j => B i j * x j) (h : ∀ i, ∑' j, B i j * x j = θ * x i)
    (h2 : Summable fun i => x i ^ 2) : matNorm B = θ :=
  (matNorm_eq_of_eigenvector hs h0 hx hc h h2).1

-- S2c lem:schur: "... the supremum defining ‖B‖ is attained at x/‖x‖"
theorem S2c {ι : Type*} [Nonempty ι] (B : ι → ι → ℝ) (x : ι → ℝ) (θ : ℝ)
    (hs : ∀ i j, B i j = B j i) (h0 : ∀ i j, 0 ≤ B i j) (hx : ∀ i, 0 < x i)
    (hc : ∀ i, Summable fun j => B i j * x j) (h : ∀ i, ∑' j, B i j * x j = θ * x i)
    (h2 : Summable fun i => x i ^ 2) : IsAttainedAt B (fun i => x i / √(∑' k, x k ^ 2)) :=
  (matNorm_eq_of_eigenvector hs h0 hx hc h h2).2

/-! ## Section 3 -/

-- S3a prop:conv-half
theorem S3a (m : ℕ) : ∑ i ∈ range (m + 1), x i * x (m - i) = 1 := conv m
-- S3b prop:conv-half: "equivalently Σ binom(2i,i) binom(2(m-i),m-i) = 4^m"
theorem S3b (m : ℕ) :
    ∑ i ∈ range (m + 1), (2 * i).choose i * (2 * (m - i)).choose (m - i) = 4 ^ m :=
  conv_centralBinom m

-- S4a thm:eig-half: M_n x = x
theorem S4a (n : ℕ) (i : Fin n) : ∑ j : Fin n, M n i j * x j = x i := by
  have := eig n i i.isLt
  rwa [Finset.sum_range] at this
-- S4b thm:eig-half: ‖M_n‖ = 1 (the article fixes n ≥ 1)
theorem S4b {n : ℕ} (hn : 1 ≤ n) : matNorm (fun i j : Fin n => M n i j) = 1 := (matNorm_M hn).1

theorem admissible {n : ℕ} (hn : 1 ≤ n) (h : ℕ → ℝ)
    (hB : matNorm (fun i j : Fin n => h (i + j)) ≤ 1)
    (hk : ∀ k, n ≤ k → k ≤ 2 * n - 2 → 0 ≤ h k) : Admissible n h := by
  have hs := matNorm_eq_specNorm hn (hankel n h)
  refine ⟨?_, fun k h1 h2 => hk k h1 (by omega)⟩
  have : ((specNorm (hankel n h) : ℝ) : EReal) ≤ 1 := hs ▸ hB
  exact_mod_cast this

-- S5a prop:extremal: ‖B‖ ≤ 1, h_k ≥ 0 for n ≤ k ≤ 2n-2 ⟹ h_0 + ... + h_{n-1} ≤ Σ x_m²
theorem S5a {n : ℕ} (hn : 1 ≤ n) (h : ℕ → ℝ) (hB : matNorm (fun i j : Fin n => h (i + j)) ≤ 1)
    (hk : ∀ k, n ≤ k → k ≤ 2 * n - 2 → 0 ≤ h k) :
    ∑ k ∈ range n, h k ≤ ∑ m ∈ range n, x m ^ 2 := sum_profile_le (admissible hn h hB hk)
-- S5b prop:extremal: "with equality if and only if B = M_n"
theorem S5b {n : ℕ} (hn : 1 ≤ n) (h : ℕ → ℝ) (hB : matNorm (fun i j : Fin n => h (i + j)) ≤ 1)
    (hk : ∀ k, n ≤ k → k ≤ 2 * n - 2 → 0 ≤ h k) :
    ∑ k ∈ range n, h k = ∑ m ∈ range n, x m ^ 2 ↔ ∀ i j : Fin n, h (i + j) = M n i j := by
  rw [sum_profile_eq_iff (admissible hn h hB hk)]
  exact ⟨fun e i j => congrFun (congrFun e i) j, fun e => by ext i j; exact e i j⟩

-- S6 lem:gosper-half
theorem S6 (k T : ℕ) : ∑ t ∈ range T, x t * x (t + k) / ((t : ℝ) + k + 1)
    = 4 * (T : ℝ) / (2 * k + 1) * x T * x (T + k) := by
  rw [gosper]; ring

-- S7a cor:closed-half: M_n[i,j] = (2n-1)/(2k+1) x_{n-1} x_{n-1-k}, k = i+j ≤ n-1
theorem S7a {n i j k : ℕ} (hk : k = i + j) (h : k < n) :
    M n i j = (2 * (n : ℝ) - 1) / (2 * k + 1) * x (n - 1) * x (n - 1 - k) := by
  subst hk; rw [M_closed h]; push_cast; ring
-- S7b cor:closed-half: "> 0"
theorem S7b {n i j : ℕ} (h : i + j < n) : 0 < M n i j := M_pos h
-- S7c cor:closed-half: "M_n[i,j] = 0 for i+j ≥ n"
theorem S7c {n i j : ℕ} (h : n ≤ i + j) : M n i j = 0 := M_eq_zero h

-- S8a-c lem:wallis
theorem S8a : StrictAnti fun m : ℕ => ((m : ℝ) + 1 / 2) * x m ^ 2 := wallis.1
theorem S8b : Tendsto (fun m : ℕ => ((m : ℝ) + 1 / 2) * x m ^ 2) atTop (𝓝 (1 / π)) := wallis.2.1
theorem S8c (m : ℕ) : 1 / π ≤ ((m : ℝ) + 1 / 2) * x m ^ 2 := wallis.2.2 m

-- S9a thm:dom-half: M_n[i,j] ≥ (1/π) · 1/(i+j+1/2) for i+j ≤ n-1
theorem S9a {n i j : ℕ} (h : i + j < n) : 1 / π * (1 / ((i : ℝ) + j + 1 / 2)) ≤ M n i j := by
  simpa [T, h] using one_div_pi_mul_T_le_M n i j
-- S9b thm:dom-half: "= (1/π) T_n[i,j]"
theorem S9b {n i j : ℕ} (h : i + j < n) :
    1 / π * (1 / ((i : ℝ) + j + 1 / 2)) = 1 / π * T n i j := by simp [T, h]

-- S10 cor:half-norm: ‖T_n‖ ≤ π for every n
theorem S10 (n : ℕ) : matNorm (fun i j : Fin n => T n i j) ≤ (π : ℝ) := matNorm_T_le n

-- S11a cor:hilbert: for all square-summable a, b: Σ a_i b_j/(i+j+1) ≤ π ‖a‖ ‖b‖
theorem S11a (a b : ℕ → ℝ) (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) :
    ∑' q : ℕ × ℕ, a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + 1)
      ≤ π * √(∑' i, a i ^ 2) * √(∑' i, b i ^ 2) := by
  have h := hilbert_inequality_l2 (toL2 a ha) (toL2 b hb)
  rw [norm_toL2, norm_toL2] at h
  exact (le_abs_self _).trans h
-- S11b cor:hilbert: the double series converges (absolutely)
theorem S11b (a b : ℕ → ℝ) (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) :
    Summable fun q : ℕ × ℕ => a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + 1) :=
  hilbert_summable (toL2 a ha) (toL2 b hb)

/-! ## Section 4 (0 < λ < 1) -/

section General
variable {l : ℝ} (h0 : 0 < l) (h1 : l < 1)

-- S12a thm:eig-gen: M_n x = x
theorem S12a (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, General.M l n i j * General.gx l j = General.gx l i := by
  have := General.eig l n i i.isLt
  rwa [Finset.sum_range] at this

include h0 h1

-- S12b thm:eig-gen: ‖M_n‖ = 1
theorem S12b {n : ℕ} (hn : 1 ≤ n) : matNorm (fun i j : Fin n => General.M l n i j) = 1 :=
  (General.matNorm_M h0 h1 hn).1

-- S13 lem:gosper-gen
theorem S13 (k T : ℕ) : ∑ t ∈ range T, General.gy l t * General.gx l (t + k) / ((t : ℝ) + k + 1)
    = T * General.gy l T * General.gx l (T + k) / ((1 - l) * (k + l)) := by
  rw [General.gosper l h0 h1]; ring

-- S14a cor:closed-gen: M_n[i,j] = (n-1+λ)/(k+λ) y_{n-1-k} x_{n-1}, k = i+j ≤ n-1
theorem S14a {n i j k : ℕ} (hk : k = i + j) (h : k < n) : General.M l n i j
    = ((n : ℝ) - 1 + l) / (k + l) * General.gy l (n - 1 - k) * General.gx l (n - 1) := by
  subst hk; rw [General.M_closed l h0 h1 h]; ring
-- S14b cor:closed-gen: "> 0"
theorem S14b {n i j : ℕ} (h : i + j < n) : 0 < General.M l n i j := General.M_pos h0 h1 h
omit h0 h1 in
-- S14c cor:closed-gen: "M_n[i,j] = 0 for i+j ≥ n"
theorem S14c {n i j : ℕ} (h : n ≤ i + j) : General.M l n i j = 0 := General.M_eq_zero l h

-- S15a lem:euler (i): u_m is strictly decreasing
theorem S15a : StrictAnti (General.gu l) := General.gu_strictAnti h0 h1
omit h0 h1 in
-- S15b lem:euler (i): u_m converges to sin(πλ)/π
theorem S15b : Tendsto (General.gu l) atTop (𝓝 (Real.sin (π * l) / π)) := General.tendsto_gu l
-- S15c lem:euler (i): u_m ≥ sin(πλ)/π for all m
theorem S15c (m : ℕ) : Real.sin (π * l) / π ≤ General.gu l m := General.sin_div_pi_le_gu h0 h1 m
-- S15d lem:euler (ii): x_m ≤ (m+1)^{λ-1} for all m ≥ 0
theorem S15d (m : ℕ) : General.gx l m ≤ ((m : ℝ) + 1) ^ (l - 1) :=
  General.gx_le_add_one_rpow h0 h1 m

-- S16 thm:dom-gen: M_n[i,j] ≥ (sin(πλ)/π) · 1/(k+λ), k = i+j ≤ n-1
theorem S16 {n i j k : ℕ} (hk : k = i + j) (h : k < n) :
    Real.sin (π * l) / π * (1 / (k + l)) ≤ General.M l n i j := by
  subst hk; rw [mul_one_div]; exact General.sin_div_pi_div_le_M l h0 h1 h
-- S16a thm:dom-gen: M_n[i,j] = (sin(πλ)/π) · R_n(k)/(k+λ), k = i+j ≤ n-1
theorem S16a {n i j k : ℕ} (hk : k = i + j) (h : k < n) :
    General.M l n i j = Real.sin (π * l) / π * (General.domRatio l n k / (k + l)) := by
  subst hk; exact General.M_eq_domRatio h0 h1 h
-- S16b thm:dom-gen: R_n(k) ≥ 1
theorem S16b {n k : ℕ} (h : k < n) : 1 ≤ General.domRatio l n k := General.one_le_domRatio h0 h1 h
-- S16c thm:dom-gen: R_n(k) is strictly decreasing in n
theorem S16c {n k : ℕ} (h : k < n) : General.domRatio l (n + 1) k < General.domRatio l n k :=
  General.domRatio_succ_lt h0 h1 h
-- S16d thm:dom-gen: R_n(k) ≤ (n/(n-k-1))^λ for k ≤ n-2
theorem S16d {n k : ℕ} (h : k + 2 ≤ n) :
    General.domRatio l n k ≤ ((n : ℝ) / ((n : ℝ) - k - 1)) ^ l := General.domRatio_le h0 h1 h
-- S16e thm:dom-gen: "M_n[i,j] decreases ... as n → ∞" (strictly, for n > i+j)
theorem S16e (i j : ℕ) : StrictAntiOn (fun n => General.M l n i j) (Set.Ioi (i + j)) :=
  General.M_strictAntiOn h0 h1 i j
-- S16f thm:dom-gen: "... to (sin(πλ)/π) · 1/(i+j+λ)"
theorem S16f (i j : ℕ) : Tendsto (fun n => General.M l n i j) atTop
    (𝓝 (Real.sin (π * l) / π * (1 / ((i : ℝ) + j + l)))) := by
  simpa using General.M_tendsto l h0 h1 i j

-- S17a thm:main: ‖T_{n,λ}‖ ≤ π / sin(πλ) for every n
theorem S17a (n : ℕ) :
    matNorm (fun i j : Fin n => General.T l n i j) ≤ (π / Real.sin (π * l) : ℝ) :=
  General.matNorm_T_le h0 h1 n
-- S17b thm:main: ‖H_λ‖ ≤ π csc(πλ)
theorem S17b : matNorm (hilbert l) ≤ (π / Real.sin (π * l) : ℝ) := General.matNorm_hilbert_le h0 h1
-- S17c thm:main: Σ a_i b_j/(i+j+λ) ≤ (π/sin πλ) ‖a‖ ‖b‖, with convergence
theorem S17c (a b : ℕ → ℝ) (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) :
    (Summable fun q : ℕ × ℕ => a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + l)) ∧
    ∑' q : ℕ × ℕ, a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + l)
      ≤ π / Real.sin (π * l) * √(∑' i, a i ^ 2) * √(∑' i, b i ^ 2) := by
  have h := General.schur_inequality_l2 l h0 h1 (toL2 a ha) (toL2 b hb)
  rw [norm_toL2, norm_toL2] at h
  exact ⟨General.schur_summable l h0 h1 (toL2 a ha) (toL2 b hb), (le_abs_self _).trans h⟩
end General

-- S17d thm:main: for λ ≥ 1/2, H_λ ≤ H_{1/2} entrywise
theorem S17d {lam : ℝ} (h : 1 / 2 ≤ lam) (i j : ℕ) : hilbert lam i j ≤ hilbert (1 / 2) i j :=
  General.hilbert_le_hilbert_half h i j
-- S17e thm:main: "so ‖H_λ‖ ≤ π for all λ ≥ 1/2"
theorem S17e {lam : ℝ} (h : 1 / 2 ≤ lam) : matNorm (hilbert lam) ≤ (π : ℝ) :=
  (matNorm_hilbert_eq_pi h).le

/-! ## Section 5 -/

-- S18a prop:exact-eig: for 0 < λ < 1, Σ_j x_j/(i+j+λ) = (π/sin πλ) x_i, with convergence
theorem S18a {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (i : ℕ) :
    HasSum (fun j : ℕ => General.gx l j / ((i : ℝ) + j + l))
      (π / Real.sin (π * l) * General.gx l i) := General.hasSum_gx_div h0 h1 i

section Small
variable {l : ℝ} (h0 : 0 < l) (h1 : l < 1 / 2)
include h0 h1

-- S18b prop:exact-eig: for 0 < λ < 1/2, x is square-summable
theorem S18b : Summable fun i => General.gx l i ^ 2 := General.gx_sq_summable l h0 h1
-- S18c prop:exact-eig: ‖H_λ‖ = π csc(πλ)
theorem S18c : matNorm (hilbert l) = (π / Real.sin (π * l) : ℝ) :=
  (matNorm_hilbert_attained h0 h1).1
-- S18d prop:exact-eig: attained at x/‖x‖
theorem S18d : IsAttainedAt (hilbert l)
    (fun i => General.gx l i / √(∑' k, General.gx l k ^ 2)) := (matNorm_hilbert_attained h0 h1).2
end Small

-- S20 thm:sharp-large: ‖H_λ‖ = π for every λ ≥ 1/2
theorem S20 {lam : ℝ} (h : 1 / 2 ≤ lam) : matNorm (hilbert lam) = (π : ℝ) :=
  matNorm_hilbert_eq_pi h

-- S21a prop:not-attained: ⟨u, H_λ v⟩ < π for all unit vectors u, v ∈ ℓ²
theorem S21a {lam : ℝ} (h : 1 / 2 ≤ lam) (u v : ℕ → ℝ)
    (hu : Summable fun i => u i ^ 2) (hu1 : ∑' i, u i ^ 2 = 1)
    (hv : Summable fun i => v i ^ 2) (hv1 : ∑' i, v i ^ 2 = 1) :
    ∑' i, u i * ∑' j, hilbert lam i j * v j < π := l2Form_hilbert_lt_pi h ⟨hu, hu1⟩ ⟨hv, hv1⟩
-- S21b prop:not-attained: the norm is not attained
theorem S21b {lam : ℝ} (h : 1 / 2 ≤ lam) : ¬ ∃ w, IsAttainedAt (hilbert lam) w :=
  fun hw => absurd ((hilbert_attainedAt_iff (by linarith)).mp hw) (not_lt.mpr h)
-- S21c the pairing in S21a converges, so `tsum` is not a junk value
theorem S21c {lam : ℝ} (h : 1 / 2 ≤ lam) (u v : ℕ → ℝ)
    (hu : Summable fun i => u i ^ 2) (hv : Summable fun i => v i ^ 2) :
    (∀ i, Summable fun j => hilbert lam i j * v j) ∧
      Summable fun i => u i * ∑' j, hilbert lam i j * v j :=
  ⟨fun i => summable_row (S20 h).le hv i, summable_l2Form Real.pi_pos.le (S20 h).le hu hv⟩

/-! ## Claims made in the text -/

-- D1, Section 2: for a finite symmetric matrix ‖A‖ is the largest |eigenvalue|
theorem D1 {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsSymm) :
    ∃ r : ℝ, matNorm (fun i j => B i j) = (r : EReal) ∧
      IsGreatest {s | ∃ μ, Module.End.HasEigenvalue (Matrix.toLin' B) μ ∧ s = |μ|} r :=
  ⟨_, matNorm_eq_specNorm hn B, isGreatest_abs_eigenvalue hn hB⟩
-- D2, Section 2: the same supremum is obtained over all unit vectors of ℓ²
theorem D2 (B : ℕ → ℕ → ℝ) : matNorm B = sSup {c : EReal | ∃ u v : ℕ → ℝ,
    IsUnitL2 u ∧ IsUnitL2 v ∧ c = ((∑' i, u i * ∑' j, B i j * v j : ℝ) : EReal)} :=
  matNorm_eq_sSup_l2 B
-- D3, Section 3: x_i = Π_{k=1}^{i} (2k-1)/(2k)
theorem D3 (i : ℕ) : x i = ∏ k ∈ Icc 1 i, (2 * (k : ℝ) - 1) / (2 * k) := x_eq_prod i
-- D4, Section 3: x is positive and strictly decreasing
theorem D4 : (∀ i, 0 < x i) ∧ StrictAnti x := ⟨x_pos, x_strictAnti⟩
-- D5, eq:ratio-half
theorem D5 (i : ℕ) : x (i + 1) / x i = (2 * (i : ℝ) + 1) / (2 * i + 2) := by
  rw [x_succ, mul_div_cancel_left₀ _ (x_pos i).ne']
-- D6, Section 3: A_n(k) = 0 for k ≥ n
theorem D6 {n k : ℕ} (h : n ≤ k) : A n k = 0 := A_eq_zero h
-- D7, Section 3: the matrix M_4
theorem D7 : (Matrix.of fun i j : Fin 4 => M 4 i j) =
    !![175 / 256, 35 / 128, 7 / 32, 5 / 16; 35 / 128, 7 / 32, 5 / 16, 0;
       7 / 32, 5 / 16, 0, 0; 5 / 16, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact M_eq_zero (by norm_num)
    | (simp only [Matrix.of_apply]; rw [M_closed (by norm_num)]
       norm_num [x, Nat.centralBinom, Nat.choose])
-- D8, proof of prop:extremal: the first-row sum of M_n is Σ x_m², so the bound is attained
theorem D8 (n : ℕ) : ∑ k ∈ range n, M n 0 k = ∑ m ∈ range n, x m ^ 2 := by
  have := sum_majorantProfile n
  simpa [majorantProfile, landau, M] using this
-- D9, after prop:extremal: the 2 × 2 matrix has norm 1 and first-row sum √2; the bound is 5/4
theorem D9 : matNorm (fun i j => signMatrix i j) = 1 ∧ ∑ j, signMatrix 0 j = √2 ∧
    ∑ m ∈ range 2, x m ^ 2 = 5 / 4 ∧ (5 / 4 : ℝ) < √2 :=
  ⟨matNorm_signMatrix, signMatrix_first_row, landau_two⟩
-- D10, after prop:extremal: the optimal value grows like (1/π) ln n
theorem D10 : Tendsto (fun n : ℕ => (∑ m ∈ range n, x m ^ 2) / Real.log n) atTop (𝓝 (1 / π)) :=
  tendsto_landau_div_log
-- D11, end of Section 3: ‖T_n‖ < π
theorem D11 (n : ℕ) : matNorm (fun i j : Fin n => T n i j) < (π : ℝ) := matNorm_T_lt_pi n
-- D12, end of Section 3: "with equality only in the limit"
theorem D12 : Tendsto (fun n => matNorm (fun i j : Fin n => T n i j)) atTop
    (𝓝 ((π : ℝ) : EReal)) := tendsto_matNorm_T
-- D13, Section 4: x_i = (-1)^i binom(-λ, i),  y_i = (-1)^i binom(λ-1, i)
theorem D13 (l : ℝ) (i : ℕ) : General.gx l i = (-1) ^ i * Ring.choose (-l) i ∧
    General.gy l i = (-1) ^ i * Ring.choose (l - 1) i :=
  ⟨General.gx_eq_choose l i, General.gy_eq_choose l i⟩
-- D14, Section 4: x and y are positive and strictly decreasing
theorem D14 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    ((∀ i, 0 < General.gx l i) ∧ StrictAnti (General.gx l)) ∧
      (∀ i, 0 < General.gy l i) ∧ StrictAnti (General.gy l) :=
  ⟨⟨General.gx_pos l h0, General.gx_strictAnti h0 h1⟩,
    General.gy_pos l h1, General.gy_strictAnti h0 h1⟩
-- D15, eq:ratio-gen
theorem D15 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (i : ℕ) :
    General.gx l (i + 1) / General.gx l i = ((i : ℝ) + l) / (i + 1) ∧
      General.gy l (i + 1) / General.gy l i = ((i : ℝ) + 1 - l) / (i + 1) := by
  rw [General.gx_succ, General.gy_succ, mul_div_cancel_left₀ _ (General.gx_pos l h0 i).ne',
    mul_div_cancel_left₀ _ (General.gy_pos l h1 i).ne']
  exact ⟨rfl, rfl⟩
-- D16, Section 4: for λ = 1/2 both sequences are the central binomial coefficients
theorem D16 (i : ℕ) : General.gx (1 / 2) i = x i ∧ General.gy (1 / 2) i = x i :=
  ⟨General.gx_half_eq i, General.gy_half_eq i⟩
-- D17, eq:conv-gen
theorem D17 (l : ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), General.gx l i * General.gy l (m - i) = 1 := General.conv l m
-- D18, Section 4: M_n is symmetric
theorem D18 (l : ℝ) (n i j : ℕ) : General.M l n i j = General.M l n j i := General.M_symm l n i j
-- D19, proof of prop:exact-eig: (1-λ) Σ_{j<N} x_j/(j+1) = 1 - x_N, and x_j → 0
theorem D19 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    (∀ N, (1 - l) * ∑ j ∈ range N, General.gx l j / ((j : ℝ) + 1) = 1 - General.gx l N) ∧
      Tendsto (General.gx l) atTop (𝓝 0) :=
  ⟨General.sum_gx_div_add_one, General.tendsto_gx h0 h1⟩
-- D20: the summary at the end of Section 5
theorem D20 {lam : ℝ} (h0 : 0 < lam) :
    (lam ≤ 1 / 2 → matNorm (hilbert lam) = (π / Real.sin (π * lam) : ℝ)) ∧
      (1 / 2 ≤ lam → matNorm (hilbert lam) = (π : ℝ)) ∧
      ((∃ w, IsAttainedAt (hilbert lam) w) ↔ lam < 1 / 2) ∧
      ((∃ u v : ℕ → ℝ, IsUnitL2 u ∧ IsUnitL2 v ∧
        ((l2Form (hilbert lam) u v : ℝ) : EReal) = matNorm (hilbert lam)) ↔ lam < 1 / 2) :=
  ⟨matNorm_hilbert_eq_csc h0, matNorm_hilbert_eq_pi, hilbert_attainedAt_iff h0,
    hilbert_attained_iff h0⟩
-- D21, introduction: the half-Hilbert matrix with entries 1/(i+j+1) has norm ≤ π
theorem D21 (n : ℕ) : matNorm (fun i j : Fin n =>
    if (i : ℕ) + j < n then 1 / ((i : ℝ) + j + 1) else 0) ≤ (π : ℝ) := matNorm_halfHilbert_le n
-- D22, end of Section 4: π csc(πλ) is decreasing in λ on (0, 1/2]
theorem D22 : StrictAntiOn (fun l : ℝ => π / Real.sin (π * l)) (Set.Ioc 0 (1 / 2)) :=
  General.csc_strictAntiOn
-- D24, Section 6: ‖G_⌈n/2⌉‖ ≤ ‖T_n‖, where G_m is the m × m section of H_1
theorem D24 (n : ℕ) : matNorm (fun i j : Fin ((n + 1) / 2) => hilbert 1 i j)
    ≤ matNorm (fun i j : Fin n => T n i j) := matNorm_section_le_matNorm_T n
-- D25, Section 6: ‖π M_n‖ = π, for every n ≥ 1
theorem D25 {n : ℕ} (hn : 1 ≤ n) : matNorm (fun i j : Fin n => π * M n i j) = (π : ℝ) :=
  matNorm_pi_mul_M hn
-- D26, proof of thm:dom-gen: R_{n+1}(k)/R_n(k), in the four forms of the display, is < 1
theorem D26 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    General.domRatio l (n + 1) k / General.domRatio l n k
        = (1 - l / ((n : ℝ) - k)) / (1 - l / n) * (1 - l ^ 2 / (n : ℝ) ^ 2) ∧
      General.domRatio l (n + 1) k / General.domRatio l n k
        = (1 - l / ((n : ℝ) - k)) * (1 + l / n) ∧
      General.domRatio l (n + 1) k / General.domRatio l n k
        = 1 - l * (k + l) / (n * ((n : ℝ) - k)) ∧
      General.domRatio l (n + 1) k < General.domRatio l n k :=
  ⟨(General.domRatio_succ_div_eq_mul h0 h1 h).2, (General.domRatio_succ_div_eq_mul h0 h1 h).1,
    General.domRatio_succ_div h0 h1 h, General.domRatio_succ_lt h0 h1 h⟩
-- D27, first remark of Section 5: ‖x‖² = Γ(1-2λ)/Γ(1-λ)² for 0 < λ < 1/2
theorem D27 {l : ℝ} (h0 : 0 < l) (h1 : l < 1 / 2) : HasSum (fun i => General.gx l i ^ 2)
    (Real.Gamma (1 - 2 * l) / Real.Gamma (1 - l) ^ 2) := General.hasSum_gx_sq h0 h1
-- D27b, first remark of Section 5: ‖x‖² blows up like 1/(π(1-2λ)) as λ ↑ 1/2
theorem D27b : Tendsto (fun l : ℝ => π * (1 - 2 * l) * ∑' i, General.gx l i ^ 2)
    (𝓝[<] (1 / 2)) (𝓝 1) := General.tendsto_mul_tsum_gx_sq
-- D28, first remark of Section 5: at λ = 1/2, x_i² ~ 1/(π i), and Σ x_i² diverges
theorem D28 : Tendsto (fun i : ℕ => (i : ℝ) * x i ^ 2) atTop (𝓝 (1 / π)) ∧
    ¬ Summable fun i => x i ^ 2 := ⟨tendsto_mul_x_sq, x_sq_not_summable⟩
-- D29, proof of prop:exact-eig, with F(a) = Σ_j x_j/(j+a): the series converges,
-- (a+1-λ) F(a+1) = a F(a) (eq:F-rec), F(i+λ) = F(λ) x_i, and F(N) = 1/(N y_N)
theorem D29 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (F : ℝ → ℝ)
    (hF : F = fun a => ∑' j : ℕ, General.gx l j / ((j : ℝ) + a)) :
    (∀ a, 0 < a → Summable fun j : ℕ => General.gx l j / ((j : ℝ) + a)) ∧
      (∀ a, 0 < a → (a + 1 - l) * F (a + 1) = a * F a) ∧
      (∀ i : ℕ, F (i + l) = F l * General.gx l i) ∧
      ∀ N : ℕ, 1 ≤ N → F N = 1 / (N * General.gy l N) := by
  subst hF
  exact ⟨fun _ ha => General.summable_gx_div_add h0 h1 ha,
    fun _ ha => General.rowSum_add_one h0 h1 ha, General.rowSum_add_self h0 h1,
    fun _ hN => General.rowSum_natCast h0 h1 hN⟩
-- D29b, last remark of Section 5: x ∉ ℓ² for λ ≥ 1/2
theorem D29b {l : ℝ} (h : 1 / 2 ≤ l) : ¬ Summable fun i => General.gx l i ^ 2 :=
  General.gx_sq_not_summable h
-- D30, Section 4: the generating functions of x and y
theorem D30 (l : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun i => General.gx l i * z ^ i) ((1 - z) ^ (-l)) ∧
      HasSum (fun i => General.gy l i * z ^ i) ((1 - z) ^ (l - 1)) :=
  ⟨General.hasSum_gx_mul_pow l hz, General.hasSum_gy_mul_pow l hz⟩
-- D32, introduction (ii): M_n ≥ (sin(πλ)/π) T_{n,λ} entrywise
theorem D32 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (n i j : ℕ) :
    Real.sin (π * l) / π * General.T l n i j ≤ General.M l n i j :=
  General.sin_div_pi_mul_T_le_M h0 h1 n i j
-- D33, Section 4: swapping x and y amounts to replacing λ by 1-λ
theorem D33 (l : ℝ) (i : ℕ) : General.gx (1 - l) i = General.gy l i ∧
    General.gy (1 - l) i = General.gx l i :=
  ⟨General.gx_one_sub l i, by rw [← General.gx_one_sub, sub_sub_cancel]⟩
-- D34, end of Section 4: ‖T_{n,λ}‖ never exceeds ‖H_λ‖
theorem D34 {l : ℝ} (h0 : 0 < l) (n : ℕ) :
    matNorm (fun i j : Fin n => General.T l n i j) ≤ matNorm (hilbert l) :=
  General.matNorm_T_le_matNorm_hilbert h0 n
-- D35, proof of thm:dom-gen: R_n(k) → 1
theorem D35 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (k : ℕ) :
    Tendsto (fun n => General.domRatio l n k) atTop (𝓝 1) := General.tendsto_domRatio h0 h1 k
-- D36, last remark of Section 5: π csc(πλ) > π for 1/2 < λ < 1
theorem D36 {l : ℝ} (h : 1 / 2 < l) (h1 : l < 1) : π < π / Real.sin (π * l) :=
  General.pi_lt_csc h h1
-- D37, proof of lem:euler: u_{m+1}/u_m = 1 - λ²/(m+1)², and u_m = λ Π_{t=1}^m (1 - λ²/t²)
theorem D37 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (m : ℕ) :
    General.gu l (m + 1) / General.gu l m = 1 - l ^ 2 / ((m : ℝ) + 1) ^ 2 ∧
      General.gu l m = l * ∏ t ∈ range m, (1 - l ^ 2 / ((t : ℝ) + 1) ^ 2) := by
  refine ⟨?_, General.gu_eq_prod l m⟩
  rw [General.gu_succ, mul_div_cancel_left₀ _ (General.gu_pos h0 h1 m).ne']
-- D38, proof of prop:exact-eig: N/(N+1-λ) ≤ F(λ) N x_N y_N ≤ 1
theorem D38 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (N : ℕ) :
    (N : ℝ) / (N + 1 - l) ≤ (∑' j : ℕ, General.gx l j / ((j : ℝ) + l)) *
        (N * General.gx l N * General.gy l N) ∧
      (∑' j : ℕ, General.gx l j / ((j : ℝ) + l)) * (N * General.gx l N * General.gy l N) ≤ 1 := by
  rw [add_sub_assoc]
  exact General.rowSum_squeeze h0 h1 N
-- D39, proof of prop:not-attained: Σ_j H_λ[i,j] w_j ≤ Σ_j w_j/(i+j+1/2) = π w_i for λ ≥ 1/2
theorem D39 {lam : ℝ} (h : 1 / 2 ≤ lam) (i : ℕ) :
    (Summable fun j => hilbert lam i j * x j) ∧
      ∑' j, hilbert lam i j * x j ≤ ∑' j : ℕ, x j / ((i : ℝ) + j + 1 / 2) ∧
      ∑' j : ℕ, x j / ((i : ℝ) + j + 1 / 2) = π * x i := by
  have hs := General.hasSum_gx_div (l := 1 / 2) (by norm_num) (by norm_num) i
  simp only [General.gx_half_eq, mul_one_div, Real.sin_pi_div_two, div_one] at hs
  refine ⟨hilbert_row_summable h i, ?_, hs.tsum_eq⟩
  rw [hs.tsum_eq]
  exact hilbert_row_le h i

-- D40, (eq:euler): sin(πλ)/π = λ Π_{t≥1} (1 - λ²/t²), with convergence
theorem D40 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    (Multipliable fun t : ℕ => 1 - l ^ 2 / ((t : ℝ) + 1) ^ 2) ∧
      Real.sin (π * l) / π = l * ∏' t : ℕ, (1 - l ^ 2 / ((t : ℝ) + 1) ^ 2) := by
  refine ⟨?_, General.sin_div_pi_eq_tprod h0 h1⟩
  simpa only [Nat.cast_one, add_comm (1 : ℝ)] using General.multipliable_euler_tail l 1
-- D41, proof of thm:dom-half and of thm:dom-gen: u_{n-1}/(k+λ) ≤ M_n[i,j]
theorem D41 {n i j : ℕ} (h : i + j < n) :
    u (n - 1) / ((i : ℝ) + j + 1 / 2) ≤ M n i j ∧
      ∀ l : ℝ, 0 < l → l < 1 → General.gu l (n - 1) / (((i + j : ℕ) : ℝ) + l) ≤ General.M l n i j :=
  ⟨u_div_le_M h, fun l h0 h1 => General.gu_div_le_M l h0 h1 h⟩
-- D42, proof of thm:dom-gen: y_{n-1} = y_{n-1-k} Π_{t=n-k}^{n-1} (1 - λ/t), and
-- sin(πλ)/π = u_{n-1} Π_{t≥n} (1 - λ²/t²)
theorem D42 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    General.gy l (n - 1) = General.gy l (n - 1 - k) * ∏ t ∈ Ico (n - k) n, (1 - l / (t : ℝ)) ∧
      Real.sin (π * l) / π
        = General.gu l (n - 1) * ∏' t : ℕ, (1 - l ^ 2 / ((n : ℝ) + t) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - 1 - k, by omega⟩
  constructor
  · have := General.gy_mul_prod_Ico l m k
    rw [show m + k + 1 - 1 = m + k by omega, show m + k - k = m by omega,
      show m + k + 1 - k = m + 1 by omega, this]
  · rw [General.tprod_euler_tail h0 h1, show m + k + 1 - 1 = m + k by omega,
      mul_div_cancel₀ _ (General.gu_pos h0 h1 _).ne']
-- D43, proof of thm:dom-gen: the bounds by Bernoulli's inequality, as products
theorem D43 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k + 2 ≤ n) :
    (((n : ℝ) - k - 1) / (n - 1)) ^ l ≤ ∏ t ∈ Ico (n - k) n, (1 - l / (t : ℝ)) ∧
      (((n : ℝ) - 1) / n) ^ l ≤ ∏' t : ℕ, (1 - l ^ 2 / ((n : ℝ) + t) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - 1 - k, by omega⟩
  have hy := General.gy_mul_rpow_le h0 h1 (m := m) (by omega) k
  have hu := General.gu_mul_rpow_le h0 h1 (m := m + k) (by omega)
  constructor
  · rw [← General.gy_mul_prod_Ico l m k] at hy
    replace hy := le_of_mul_le_mul_left hy (General.gy_pos l h1 m)
    rw [show m + k + 1 - k = m + 1 by omega,
      show ((m + k + 1 : ℕ) : ℝ) - k - 1 = m by push_cast; ring,
      show ((m + k + 1 : ℕ) : ℝ) - 1 = (m : ℝ) + k by push_cast; ring]
    exact hy
  · rw [General.tprod_euler_tail h0 h1, le_div_iff₀ (General.gu_pos h0 h1 _), mul_comm,
      show ((m + k + 1 : ℕ) : ℝ) - 1 = ((m + k : ℕ) : ℝ) by push_cast; ring,
      show ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring]
    exact hu
-- D44, Section 4, the Γ function: x_i = Γ(i+λ)/(Γ(λ) i!) and y_i = Γ(i+1-λ)/(Γ(1-λ) i!)
theorem D44 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (i : ℕ) :
    General.gx l i = Real.Gamma (i + l) / (Real.Gamma l * (i.factorial : ℝ)) ∧
      General.gy l i = Real.Gamma (i + 1 - l) / (Real.Gamma (1 - l) * (i.factorial : ℝ)) := by
  rw [General.gx_eq_Gamma l h0, General.gy_eq_Gamma l h1, Real.Gamma_nat_eq_factorial]
  exact ⟨rfl, rfl⟩
-- D45, Section 4, the Γ function: R_n(k) = g(n)/g(n-k-λ) for k ≤ n-1
theorem D45 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) : General.domRatio l n k
    = General.gammaRatio l n / General.gammaRatio l ((n : ℝ) - k - l) :=
  General.domRatio_eq_gammaRatio h0 h1 h
-- D46, Section 4, the Γ function: g is nondecreasing on (0,∞), and for a ≥ 1
-- (a+λ-1)^λ ≤ g(a) ≤ a^λ
theorem D46 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    MonotoneOn (General.gammaRatio l) (Set.Ioi 0) ∧
      ∀ a : ℝ, 1 ≤ a → (a + l - 1) ^ l ≤ General.gammaRatio l a ∧ General.gammaRatio l a ≤ a ^ l :=
  ⟨General.gammaRatio_monotoneOn h0, fun _ ha =>
    ⟨General.le_gammaRatio h0 h1 (by linarith), General.gammaRatio_le h0 h1 (by linarith)⟩⟩
-- D47, Section 2: "Hilbert's inequality is exactly the statement ‖H‖ ≤ π"
theorem D47 : matNorm (hilbert 1) ≤ ((π : ℝ) : EReal) ↔
    ∀ a b : ℕ → ℝ, Summable (fun i => a i ^ 2) → Summable (fun i => b i ^ 2) →
      (Summable fun q : ℕ × ℕ => a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + 1)) ∧
      ∑' q : ℕ × ℕ, a q.1 * b q.2 / ((q.1 : ℝ) + q.2 + 1)
        ≤ π * √(∑' i, a i ^ 2) * √(∑' i, b i ^ 2) := matNorm_hilbert_le_iff one_pos π
-- D48, Section 2: for a bounded matrix the pairing converges on ℓ² (so D2 is not about junk values)
theorem D48 (B : ℕ → ℕ → ℝ) (C : ℝ) (hC : matNorm B ≤ (C : EReal)) (u v : ℕ → ℝ)
    (hu : Summable fun i => u i ^ 2) (hv : Summable fun i => v i ^ 2) :
    (∀ i, Summable fun j => B i j * v j) ∧ Summable fun i => u i * ∑' j, B i j * v j :=
  ⟨fun i => summable_row hC hv i, summable_l2Form (bound_nonneg hC) hC hu hv⟩
-- D49, Section 3: x_0 = 1, x_1 = 1/2, x_2 = 3/8, x_3 = 5/16
theorem D49 : x 0 = 1 ∧ x 1 = 1 / 2 ∧ x 2 = 3 / 8 ∧ x 3 = 5 / 16 := x_values
-- D50, proof of prop:conv-half: Σ x_i z^i = (1-z)^{-1/2}, and
-- (-1)^i binom(-1/2, i) = binom(2i,i)/4^i
theorem D50 : (∀ z : ℝ, |z| < 1 → HasSum (fun i => x i * z ^ i) ((1 - z) ^ (-(1 / 2 : ℝ)))) ∧
    ∀ i : ℕ, (-1) ^ i * Ring.choose (-(1 / 2 : ℝ)) i = x i :=
  ⟨fun _ hz => hasSum_x_mul_pow hz, fun i => (x_eq_choose i).symm⟩
-- D51, Section 3: M_n is symmetric
theorem D51 (n i j : ℕ) : M n i j = M n j i := M_symm n i j
-- D52, proofs of thm:eig-half and thm:eig-gen: F(i) = Σ_j A_n(i+j) x_j = x_i + ... + x_{n-1}
theorem D52 (n i : ℕ) : ∑ j ∈ range n, A n (i + j) * x j = ∑ s ∈ Ico i n, x s ∧
    ∀ l : ℝ, ∑ j ∈ range n, General.A l n (i + j) * General.gx l j
      = ∑ s ∈ Ico i n, General.gx l s :=
  ⟨sum_A_mul_x n i, fun l => General.sum_A_mul_gx l n i⟩
-- D53, proof of prop:extremal: with c_k = Σ x_i x_j over 0 ≤ i, j ≤ n-1, i+j = k:
-- c_k = 1 for k ≤ n-1, c_k > 0 for n ≤ k ≤ 2n-2, and Σ c_k h_k = ⟨x, Bx⟩
theorem D53 (n : ℕ) (c : ℕ → ℝ) (hc : ∀ k, c k =
    ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 = k), x p.1 * x p.2) (h : ℕ → ℝ) :
    (∀ k, k < n → c k = 1) ∧ (∀ k, n ≤ k → k + 2 ≤ 2 * n → 0 < c k) ∧
      ∑ k ∈ range (2 * n - 1), c k * h k
        = ∑ i ∈ range n, ∑ j ∈ range n, x i * h (i + j) * x j := by
  obtain rfl : c = convCoeff n := funext hc
  exact ⟨fun _ => convCoeff_eq_one, fun _ => convCoeff_pos, sum_convCoeff_mul n h⟩
-- D54, proof of prop:extremal: if the first-row sum equals Σ x_m², then h_k = 0 for k ≥ n,
-- Bx = x, and h_i = x_i - Σ_{j=1}^{n-1-i} h_{i+j} x_j
theorem D54 {n : ℕ} (hn : 1 ≤ n) (h : ℕ → ℝ) (hB : matNorm (fun i j : Fin n => h (i + j)) ≤ 1)
    (hk : ∀ k, n ≤ k → k ≤ 2 * n - 2 → 0 ≤ h k)
    (heq : ∑ k ∈ range n, h k = ∑ m ∈ range n, x m ^ 2) :
    (∀ k, n ≤ k → k + 2 ≤ 2 * n → h k = 0) ∧
      (∀ i, i < n → ∑ j ∈ range n, h (i + j) * x j = x i) ∧
      ∀ i, i < n → h i = x i - ∑ j ∈ Icc 1 (n - 1 - i), h (i + j) * x j :=
  profile_recursion (admissible hn h hB hk) heq
-- D55, after prop:extremal: x_m² ≥ 1/(π(m+1/2)), "with equality in the limit" (S8b)
theorem D55 (m : ℕ) : 1 / (π * ((m : ℝ) + 1 / 2)) ≤ x m ^ 2 := one_div_le_x_sq m
-- D56, Section 3: Wallis's product π/2 = Π_{k≥1} (2k/(2k-1)) (2k/(2k+1))
theorem D56 : Tendsto
    (fun m : ℕ => ∏ k ∈ Icc 1 m, 2 * (k : ℝ) / (2 * k - 1) * (2 * k / (2 * k + 1)))
    atTop (𝓝 (π / 2)) := tendsto_wallis_product
-- D57, proof of lem:wallis: u_{m+1}/u_m = (4m²+8m+3)/(4m²+8m+4) < 1; 2u_m = Π (2k-1)(2k+1)/(2k)²
theorem D57 (m : ℕ) : (u (m + 1) / u m = (4 * (m : ℝ) ^ 2 + 8 * m + 3) / (4 * m ^ 2 + 8 * m + 4) ∧
      u (m + 1) / u m < 1) ∧
    2 * u m = ∏ k ∈ Icc 1 m, (2 * (k : ℝ) - 1) * (2 * k + 1) / (2 * k) ^ 2 :=
  ⟨u_succ_div m, two_mul_u_eq_prod m⟩
-- D58, proof of cor:half-norm, end of Section 3, Section 6: 0 ≤ (1/π) T_n ≤ M_n, strictly for
-- i+j ≤ n-1, and T_n ≤ π M_n, entrywise
theorem D58 (n i j : ℕ) : 0 ≤ 1 / π * T n i j ∧ 1 / π * T n i j ≤ M n i j ∧
    (i + j < n → 1 / π * T n i j < M n i j) ∧ T n i j ≤ π * M n i j :=
  ⟨mul_nonneg (by positivity) (T_nonneg n i j), one_div_pi_mul_T_le_M n i j,
    one_div_pi_mul_T_lt_M, T_le_pi_mul_M n i j⟩
-- D59, proof of cor:hilbert: the first two steps of the display
theorem D59 (N : ℕ) (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ range N, ∑ j ∈ range N, a i * b j / ((i : ℝ) + j + 1)
        ≤ ∑ i ∈ range N, ∑ j ∈ range N, a i * b j / ((i : ℝ) + j + 1 / 2) ∧
      ∑ i ∈ range N, ∑ j ∈ range N, a i * b j / ((i : ℝ) + j + 1 / 2)
        = ∑ i ∈ range N, ∑ j ∈ range N, a i * T (2 * N) i j * b j := sum_div_add_one_le N a b ha hb
-- D60, Section 4: for λ = 1/2 the matrices M_n and T_n are those of Section 3
theorem D60 (n i j : ℕ) : General.M (1 / 2) n i j = M n i j ∧ General.T (1 / 2) n i j = T n i j :=
  ⟨General.M_half_eq n i j, General.T_half_eq n i j⟩
-- D61, Section 4: swapping x and y produces the correlations for 1-λ, and π csc(πλ) is symmetric
theorem D61 (l : ℝ) (n k : ℕ) :
    General.A (1 - l) n k = ∑ t ∈ range (n - k), General.gx l t * General.gy l (t + k) ∧
      π / Real.sin (π * (1 - l)) = π / Real.sin (π * l) :=
  ⟨General.A_one_sub l n k, General.csc_one_sub l⟩
-- D62, proof of lem:euler (ii): (m+1)^{1-λ} x_m is nonincreasing
theorem D62 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (m : ℕ) :
    ((m : ℝ) + 2) ^ (1 - l) * General.gx l (m + 1) ≤ ((m : ℝ) + 1) ^ (1 - l) * General.gx l m :=
  General.rpow_mul_gx_succ_le h0 h1 m
-- D63, proof of thm:dom-gen: for t ≥ 2, 1 - λ/t ≥ ((t-1)/t)^λ and
-- 1 - λ²/t² ≥ 1 - λ/t² ≥ ((t-1)(t+1)/t²)^λ
theorem D63 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {t : ℕ} (ht : 2 ≤ t) :
    (((t : ℝ) - 1) / t) ^ l ≤ 1 - l / t ∧
      1 - l / (t : ℝ) ^ 2 ≤ 1 - l ^ 2 / (t : ℝ) ^ 2 ∧
      (((t : ℝ) - 1) * (t + 1) / (t : ℝ) ^ 2) ^ l ≤ 1 - l / (t : ℝ) ^ 2 :=
  ⟨General.sub_one_div_rpow_le h0 h1 (by omega),
    (General.sub_one_mul_add_one_div_rpow_le h0 h1 (by omega)).2,
    (General.sub_one_mul_add_one_div_rpow_le h0 h1 (by omega)).1⟩
-- D64, Section 4: "of which Wallis's product is the case λ = 1/2", factor by factor
theorem D64 {k : ℕ} (hk : 1 ≤ k) : 1 - (1 / 2 : ℝ) ^ 2 / (k : ℝ) ^ 2
    = (2 * (k : ℝ) / (2 * k - 1) * (2 * k / (2 * k + 1)))⁻¹ := General.euler_factor_half hk
-- D65, thm:dom-gen: R_n(k) is the limit of the partial products in its definition
theorem D65 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    Tendsto (fun N => (∏ t ∈ Ico (n - k) n, (1 - l / (t : ℝ))⁻¹) *
      ∏ t ∈ Ico n (n + N), (1 - l ^ 2 / (t : ℝ) ^ 2)⁻¹) atTop (𝓝 (General.domRatio l n k)) :=
  General.tendsto_prod_domRatio h0 h1 h
-- D66, end of Section 4: "the limiting norm": ‖T_{n,λ}‖ → ‖H_λ‖
theorem D66 {l : ℝ} (h0 : 0 < l) :
    Tendsto (fun n => matNorm (fun i j : Fin n => General.T l n i j)) atTop
      (𝓝 (matNorm (hilbert l))) := General.tendsto_matNorm_T h0
-- D67, remarks of Section 5: ‖x‖² = ₂F₁(λ,λ;1;1), and F(a) = (1/a) ₂F₁(λ,a;a+1;1)
theorem D67 (l : ℝ) : ∑' i, General.gx l i ^ 2 = ordinaryHypergeometric (𝔸 := ℝ) l l 1 (1 : ℝ) ∧
    ∀ a : ℝ, 0 < a → ∑' j : ℕ, General.gx l j / ((j : ℝ) + a)
      = 1 / a * ordinaryHypergeometric (𝔸 := ℝ) l a (a + 1) (1 : ℝ) :=
  ⟨General.tsum_gx_sq_eq_hypergeometric l, fun _ ha => General.rowSum_eq_hypergeometric l ha⟩
-- D68, proof of prop:exact-eig: the telescoping identity, F is decreasing, N x_N y_N → sin(πλ)/π
theorem D68 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    (∀ (j : ℕ) (a : ℝ), 0 < a →
      (j : ℝ) * General.gx l j / (j + a)
          - ((j + 1 : ℕ) : ℝ) * General.gx l (j + 1) / ((j + 1 : ℕ) + a)
        = (a + 1 - l) * (General.gx l j / (j + (a + 1))) - a * (General.gx l j / (j + a))) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → ∑' j : ℕ, General.gx l j / ((j : ℝ) + b)
      ≤ ∑' j : ℕ, General.gx l j / ((j : ℝ) + a)) ∧
    Tendsto (fun N : ℕ => (N : ℝ) * General.gx l N * General.gy l N) atTop
      (𝓝 (Real.sin (π * l) / π)) :=
  ⟨fun j _ ha => (General.gx_div_telescope j ha).symm, fun _ _ ha hab =>
    General.rowSum_anti h0 h1 ha hab, General.tendsto_mul_gx_mul_gy h0⟩
-- D69, proof of thm:sharp-large: Σ_{k<n} 1/(k+λ) ≤ Σ_{i,j<n} w_i w_j/(i+j+λ)
theorem D69 {lam : ℝ} (h : 1 / 2 ≤ lam) (n : ℕ) :
    ∑ k ∈ range n, 1 / ((k : ℝ) + lam)
      ≤ ∑ i ∈ range n, ∑ j ∈ range n, x i * x j / ((i : ℝ) + j + lam) :=
  General.sum_inv_le_bilin (by linarith) n
-- D70, proof of prop:not-attained: the series converge absolutely, and
-- π - ⟨u, H_λ v⟩ ≥ (1/2) Σ H_λ[i,j] w_i w_j (u_i/w_i - v_j/w_j)²
theorem D70 {lam : ℝ} (h : 1 / 2 ≤ lam) (u v : ℕ → ℝ)
    (hu : Summable fun i => u i ^ 2) (hu1 : ∑' i, u i ^ 2 = 1)
    (hv : Summable fun i => v i ^ 2) (hv1 : ∑' i, v i ^ 2 = 1) :
    (Summable fun q : ℕ × ℕ => u q.1 * v q.2 / ((q.1 : ℝ) + q.2 + lam)) ∧
    (Summable fun q : ℕ × ℕ => hilbert lam q.1 q.2 * (x q.1 * x q.2)
      * (u q.1 / x q.1 - v q.2 / x q.2) ^ 2) ∧
    1 / 2 * ∑' q : ℕ × ℕ, hilbert lam q.1 q.2 * (x q.1 * x q.2)
        * (u q.1 / x q.1 - v q.2 / x q.2) ^ 2
      ≤ π - ∑' q : ℕ × ℕ, u q.1 * v q.2 / ((q.1 : ℝ) + q.2 + lam) :=
  ⟨General.summable_hilbert_of_half_le h hu hv,
    General.half_tsum_defect_le h ⟨hu, hu1⟩ ⟨hv, hv1⟩⟩
-- D71, Section 6: the summand of lem:gosper-gen is a hypergeometric term
theorem D71 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (t k : ℕ) :
    General.gy l (t + 1) * General.gx l (t + 1 + k) / (((t + 1 : ℕ) : ℝ) + k + 1)
        / (General.gy l t * General.gx l (t + k) / ((t : ℝ) + k + 1))
      = ((t : ℝ) + 1 - l) * (t + k + l) / ((t + 1) * (t + k + 2)) :=
  General.gosper_term_ratio h0 h1 t k

end PaperCheck

/-! ## Axioms -/

open Lean Elab Command in
/-- Fail unless every theorem in the namespace `PaperCheck` uses only the standard axioms. -/
elab "check_paper_axioms" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂.toList do
    unless (`PaperCheck).isPrefixOf name do continue
    unless info matches .thmInfo _ do continue
    count := count + 1
    for ax in ← liftCoreM (collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  if count < 100 then throwError "only {count} theorems found"

check_paper_axioms
