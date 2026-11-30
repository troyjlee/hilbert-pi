/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import HilbertPi.General.DomRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The Γ function (paper Section 4, remark on `Γ`)

The sequences and the ratio `R_n(k)` in terms of the Γ function:

* `gx_eq_Gamma`, `gy_eq_Gamma` — `x_i = Γ(i+λ)/(Γ(λ) i!)` and `y_i = Γ(i+1-λ)/(Γ(1-λ) i!)`;
* `domRatio_eq_gammaRatio` — `R_n(k) = g(n)/g(n-k-λ)`, where `g(a) = Γ(a+λ)/Γ(a)`, by Euler's
  reflection formula;
* `gammaRatio_monotoneOn` — `g` is nondecreasing, by the log-convexity of `Γ`;
* `le_gammaRatio`, `gammaRatio_le` — Wendel's bounds `(a+λ-1)^λ ≤ g(a) ≤ a^λ`.

None of this is used in the proofs of Schur's theorem or of its sharpness.
-/

namespace HilbertPi.General

open Real Finset

variable (l : ℝ)

/-! ### Connection to the Γ function -/

/-- Pochhammer product: `(∏_{t<i} (t+c)) * Γ(c) = Γ(i+c)` for `c > 0`. -/
lemma prod_add_mul_Gamma (c : ℝ) (hc : 0 < c) (i : ℕ) :
    (∏ t ∈ range i, ((t : ℝ) + c)) * Gamma c = Gamma ((i : ℝ) + c) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hne : ((n : ℝ) + c) ≠ 0 := by positivity
    have hstep : Gamma (((n : ℝ) + c) + 1) = ((n : ℝ) + c) * Gamma ((n : ℝ) + c) :=
      Real.Gamma_add_one hne
    calc (∏ t ∈ range n, ((t : ℝ) + c)) * ((n : ℝ) + c) * Gamma c
        = ((n : ℝ) + c) * ((∏ t ∈ range n, ((t : ℝ) + c)) * Gamma c) := by ring
      _ = ((n : ℝ) + c) * Gamma ((n : ℝ) + c) := by rw [ih]
      _ = Gamma (((n : ℝ) + c) + 1) := hstep.symm
      _ = Gamma (((n : ℝ) + 1) + c) := by ring_nf
      _ = Gamma (((n + 1 : ℕ) : ℝ) + c) := by push_cast; ring_nf

/-- `(∏_{t<i} (t+1)) = Γ(i+1)`. -/
lemma prod_add_one_eq_Gamma (i : ℕ) :
    (∏ t ∈ range i, ((t : ℝ) + 1)) = Gamma ((i : ℝ) + 1) := by
  have h := prod_add_mul_Gamma 1 (by norm_num) i
  rw [Real.Gamma_one, mul_one] at h
  rw [h]

/-- Γ closed form for `gx` (paper Section 4). -/
lemma gx_eq_Gamma (hl0 : 0 < l) (i : ℕ) :
    gx l i = Gamma ((i : ℝ) + l) / (Gamma l * Gamma ((i : ℝ) + 1)) := by
  have hp := prod_add_mul_Gamma l hl0 i
  have hq := prod_add_one_eq_Gamma i
  have hGl : Gamma l ≠ 0 := (Real.Gamma_pos_of_pos hl0).ne'
  rw [gx, Finset.prod_div_distrib, hq,
    show (∏ t ∈ range i, ((t : ℝ) + l)) = Gamma ((i : ℝ) + l) / Gamma l from by
      rw [eq_div_iff hGl]; exact hp, div_div]

/-- Γ closed form for `gy` (paper Section 4). -/
lemma gy_eq_Gamma (hl1 : l < 1) (i : ℕ) :
    gy l i = Gamma ((i : ℝ) + 1 - l) / (Gamma (1 - l) * Gamma ((i : ℝ) + 1)) := by
  have h1l : 0 < 1 - l := by linarith
  have hp := prod_add_mul_Gamma (1 - l) h1l i
  have hq := prod_add_one_eq_Gamma i
  have hGl : Gamma (1 - l) ≠ 0 := (Real.Gamma_pos_of_pos h1l).ne'
  have hcong : (∏ t ∈ range i, ((t : ℝ) + 1 - l))
      = (∏ t ∈ range i, ((t : ℝ) + (1 - l))) :=
    Finset.prod_congr rfl fun t _ => by ring
  rw [gy, Finset.prod_div_distrib, hq, hcong,
    show (∏ t ∈ range i, ((t : ℝ) + (1 - l))) = Gamma ((i : ℝ) + (1 - l)) / Gamma (1 - l) from by
      rw [eq_div_iff hGl]; exact hp,
    show (i : ℝ) + (1 - l) = (i : ℝ) + 1 - l by ring, div_div]

/-! ### Monotonicity of `g(a) = Γ(a+l)/Γ(a)` from log-convexity -/

/-- The increment `log Γ(a+l) - log Γ a` is nondecreasing in `a` (paper, remark on `Γ`
in Section 4); equivalently `g(a) = Γ(a+l)/Γ(a)` is nondecreasing. -/
lemma g_mono (hl0 : 0 < l) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Gamma (a + l) / Gamma a ≤ Gamma (b + l) / Gamma b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have hGal := Real.Gamma_pos_of_pos (by linarith : (0:ℝ) < a + l)
  have hGbl := Real.Gamma_pos_of_pos (by linarith : (0:ℝ) < b + l)
  rcases eq_or_lt_of_le hab with hEq | hLt
  · rw [hEq]
  -- log-increment inequality
  set F : ℝ → ℝ := fun x => Real.log (Gamma x) with hF
  have hconv : ConvexOn ℝ (Set.Ioi 0) F := Real.convexOn_log_Gamma
  have hbal : 0 < b - a + l := by linarith
  set s : ℝ := l / (b - a + l) with hs
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : 0 ≤ 1 - s := by
    rw [hs]; rw [sub_nonneg, div_le_one hbal]; linarith
  have hsum : (1 - s) + s = 1 := by ring
  have hne : (b - a + l) ≠ 0 := ne_of_gt hbal
  have hmemA : a ∈ Set.Ioi (0:ℝ) := ha
  have hmemBl : (b + l) ∈ Set.Ioi (0:ℝ) := by simp only [Set.mem_Ioi]; linarith
  have e1 : (1 - s) * a + s * (b + l) = a + l := by rw [hs]; field_simp; ring
  have e2 : s * a + (1 - s) * (b + l) = b := by rw [hs]; field_simp; ring
  have c1 := hconv.2 hmemA hmemBl hs1 hs0 hsum
  have c2 := hconv.2 hmemA hmemBl hs0 hs1 (by ring : s + (1 - s) = 1)
  simp only [smul_eq_mul, e1] at c1
  simp only [smul_eq_mul, e2] at c2
  -- c1 : F (a+l) ≤ (1-s) F a + s F (b+l)
  -- c2 : F b ≤ s F a + (1-s) F (b+l)
  have hincr : F (a + l) - F a ≤ F (b + l) - F b := by
    have := add_le_add c1 c2
    simp only [hF] at this ⊢
    nlinarith [this]
  -- convert increment inequality on logs to the ratio inequality
  have hla : Real.log (Gamma (a + l) / Gamma a) ≤ Real.log (Gamma (b + l) / Gamma b) := by
    rw [Real.log_div hGal.ne' hGa.ne', Real.log_div hGbl.ne' hGb.ne']
    simpa [hF] using hincr
  have hpos1 : 0 < Gamma (a + l) / Gamma a := by positivity
  have hpos2 : 0 < Gamma (b + l) / Gamma b := by positivity
  exact (Real.log_le_log_iff hpos1 hpos2).mp hla

/-! ### Wendel's bounds -/

/-- **Wendel's upper bound** (paper, remark on `Γ` in Section 4): `Γ(a+λ) ≤ Γ(a) · a^λ` for
`a > 0`, from log-convexity of `Γ`. -/
lemma Gamma_add_le (hl0 : 0 < l) (hl1 : l < 1) {a : ℝ} (ha : 0 < a) :
    Gamma (a + l) ≤ Gamma a * a ^ l := by
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  have hGa := Real.Gamma_pos_of_pos ha
  have hGa1 := Real.Gamma_pos_of_pos ha1
  have hGal := Real.Gamma_pos_of_pos (show (0:ℝ) < a + l by linarith)
  set F : ℝ → ℝ := fun x => Real.log (Gamma x) with hF
  have hconv : ConvexOn ℝ (Set.Ioi 0) F := Real.convexOn_log_Gamma
  have hcomb : (1 - l) * a + l * (a + 1) = a + l := by ring
  have hc := hconv.2 (show a ∈ Set.Ioi (0:ℝ) from ha)
    (show a + 1 ∈ Set.Ioi (0:ℝ) from ha1) (by linarith : (0:ℝ) ≤ 1 - l)
    (le_of_lt hl0) (by ring : (1 - l) + l = 1)
  simp only [smul_eq_mul, hcomb] at hc
  -- hc : F (a+l) ≤ (1-l) F a + l F (a+1)
  have hGa1eq : Real.log (Gamma (a + 1)) = Real.log a + Real.log (Gamma a) := by
    rw [Real.Gamma_add_one (ne_of_gt ha), Real.log_mul (ne_of_gt ha) (ne_of_gt hGa)]
  have hlog : Real.log (Gamma (a + l)) ≤ Real.log (Gamma a) + l * Real.log a := by
    simp only [hF] at hc
    rw [hGa1eq] at hc
    nlinarith [hc]
  -- exponentiate
  have hrpow : a ^ l = Real.exp (l * Real.log a) := by
    rw [Real.rpow_def_of_pos ha]; ring_nf
  rw [hrpow]
  calc Gamma (a + l) = Real.exp (Real.log (Gamma (a + l))) := (Real.exp_log hGal).symm
    _ ≤ Real.exp (Real.log (Gamma a) + l * Real.log a) := by
        apply Real.exp_le_exp.mpr hlog
    _ = Gamma a * Real.exp (l * Real.log a) := by
        rw [Real.exp_add, Real.exp_log hGa]

/-- **Wendel's lower bound** (paper, remark on `Γ` in Section 4): `Γ(a) · (a+λ-1)^λ ≤ Γ(a+λ)`
for `a + λ > 1`, from log-convexity of `Γ`. -/
lemma le_Gamma_add (hl0 : 0 < l) (hl1 : l < 1) {a : ℝ} (ha1 : 1 < a + l) :
    Gamma a * (a + l - 1) ^ l ≤ Gamma (a + l) := by
  have hb : (0 : ℝ) < a + l - 1 := by linarith
  have ha : (0 : ℝ) < a := by linarith
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have hGal := Real.Gamma_pos_of_pos (show (0:ℝ) < a + l by linarith)
  set F : ℝ → ℝ := fun x => Real.log (Gamma x) with hF
  have hconv : ConvexOn ℝ (Set.Ioi 0) F := Real.convexOn_log_Gamma
  -- a = λ·(a+λ-1) + (1-λ)·(a+λ)
  have hcomb : l * (a + l - 1) + (1 - l) * (a + l) = a := by ring
  have hc := hconv.2 (show (a + l - 1) ∈ Set.Ioi (0:ℝ) from hb)
    (show (a + l) ∈ Set.Ioi (0:ℝ) by simp only [Set.mem_Ioi]; linarith)
    (le_of_lt hl0) (by linarith : (0:ℝ) ≤ 1 - l) (by ring : l + (1 - l) = 1)
  simp only [smul_eq_mul, hcomb] at hc
  -- hc : F a ≤ l F(a+λ-1) + (1-l) F(a+λ)
  have hstep : Gamma (a + l) = (a + l - 1) * Gamma (a + l - 1) := by
    rw [← Real.Gamma_add_one (ne_of_gt hb)]; congr 1; ring
  have hGbeq : Real.log (Gamma (a + l - 1)) = Real.log (Gamma (a + l)) - Real.log (a + l - 1) := by
    rw [hstep, Real.log_mul (ne_of_gt hb) (ne_of_gt hGb)]; ring
  have hlog : Real.log (Gamma a) ≤ Real.log (Gamma (a + l)) - l * Real.log (a + l - 1) := by
    simp only [hF] at hc
    rw [hGbeq] at hc
    nlinarith [hc]
  have hrpow : (a + l - 1) ^ l = Real.exp (l * Real.log (a + l - 1)) := by
    rw [Real.rpow_def_of_pos hb]; ring_nf
  rw [hrpow]
  rw [← Real.exp_log hGa, ← Real.exp_log hGal, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [hlog]

/-- Decay bound (paper, remark on `Γ` in Section 4): `gx λ m ≤ m^{λ-1} / Γ(λ)` for `m ≥ 1`. -/
lemma gx_le_rpow (hl0 : 0 < l) (hl1 : l < 1) {m : ℕ} (hm : 1 ≤ m) :
    gx l m ≤ (m : ℝ) ^ (l - 1) / Gamma l := by
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hGl := Real.Gamma_pos_of_pos hl0
  have hGm := Real.Gamma_pos_of_pos hmpos
  have hΓm1 : Gamma ((m : ℝ) + 1) = (m : ℝ) * Gamma (m : ℝ) := Real.Gamma_add_one (ne_of_gt hmpos)
  have hW := Gamma_add_le l hl0 hl1 hmpos   -- Γ(m+l) ≤ Γm * m^l
  have hrpow : (m : ℝ) ^ (l - 1) * (m : ℝ) = (m : ℝ) ^ l := by
    calc (m : ℝ) ^ (l - 1) * (m : ℝ)
        = (m : ℝ) ^ (l - 1) * (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ ((l - 1) + 1) := (Real.rpow_add hmpos _ _).symm
      _ = (m : ℝ) ^ l := by rw [show (l - 1) + 1 = l by ring]
  rw [gx_eq_Gamma l hl0 m, hΓm1, div_le_div_iff₀ (by positivity) hGl]
  have key : (m : ℝ) ^ (l - 1) * (Gamma l * ((m : ℝ) * Gamma (m : ℝ)))
      = Gamma l * Gamma (m : ℝ) * (m : ℝ) ^ l := by rw [← hrpow]; ring
  rw [key]
  calc Gamma ((m : ℝ) + l) * Gamma l
      ≤ (Gamma (m : ℝ) * (m : ℝ) ^ l) * Gamma l := mul_le_mul_of_nonneg_right hW (le_of_lt hGl)
    _ = Gamma l * Gamma (m : ℝ) * (m : ℝ) ^ l := by ring

/-! ### `M` in terms of `Γ` -/

/-- `M l n i j` in closed Γ form: a constant times `Γ(n+l)/Γ(n) · Γ(n-k-l)/Γ(n-k)`
(paper, remark on `Γ` in Section 4), the shape used for both the limit and monotonicity. -/
lemma M_gamma (hl0 : 0 < l) (hl1 : l < 1) {n i j : ℕ} (h : i + j < n) :
    M l n i j = (Real.sin (π * l) / π) * (1 / (((i + j : ℕ) : ℝ) + l))
      * (Gamma ((n : ℝ) + l) / Gamma (n : ℝ)
        * (Gamma ((n : ℝ) - ((i + j : ℕ) : ℝ) - l) / Gamma ((n : ℝ) - ((i + j : ℕ) : ℝ)))) := by
  have hnpos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hknk : ((i + j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : (i + j) + 1 ≤ n)
  have h1l : (0 : ℝ) < 1 - l := by linarith
  have hN : (0 : ℝ) < (n : ℝ) := by linarith
  have hNK : (0 : ℝ) < (n : ℝ) - ((i + j : ℕ) : ℝ) := by linarith
  have hNKl : (0 : ℝ) < (n : ℝ) - ((i + j : ℕ) : ℝ) - l := by linarith
  have hN1l : (0 : ℝ) < (n : ℝ) - 1 + l := by linarith
  have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hc2 : ((n - 1 - (i + j) : ℕ) : ℝ) = (n : ℝ) - ((i + j : ℕ) : ℝ) - 1 := by
    rw [show n - 1 - (i + j) = n - ((i + j) + 1) by omega,
      Nat.cast_sub (by omega : (i + j) + 1 ≤ n)]
    push_cast; ring
  have hgxv : gx l (n - 1) = Gamma ((n : ℝ) - 1 + l) / (Gamma l * Gamma (n : ℝ)) := by
    rw [gx_eq_Gamma l hl0 (n - 1), show ((n - 1 : ℕ) : ℝ) + l = (n : ℝ) - 1 + l by rw [hc1],
      show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [hc1]; ring]
  have hgyv : gy l (n - 1 - (i + j))
      = Gamma ((n : ℝ) - ((i + j : ℕ) : ℝ) - l)
          / (Gamma (1 - l) * Gamma ((n : ℝ) - ((i + j : ℕ) : ℝ))) := by
    rw [gy_eq_Gamma l hl1 (n - 1 - (i + j)),
      show ((n - 1 - (i + j) : ℕ) : ℝ) + 1 - l = (n : ℝ) - ((i + j : ℕ) : ℝ) - l by rw [hc2]; ring,
      show ((n - 1 - (i + j) : ℕ) : ℝ) + 1 = (n : ℝ) - ((i + j : ℕ) : ℝ) by rw [hc2]; ring]
  have hne : ((n : ℝ) - 1 + l) ≠ 0 := ne_of_gt hN1l
  have he : Gamma ((n : ℝ) + l) = ((n : ℝ) - 1 + l) * Gamma ((n : ℝ) - 1 + l) := by
    rw [← Real.Gamma_add_one hne]; congr 1; ring
  have gGl : Gamma l ≠ 0 := (Real.Gamma_pos_of_pos hl0).ne'
  have gG1l : Gamma (1 - l) ≠ 0 := (Real.Gamma_pos_of_pos h1l).ne'
  have gGN : Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hN).ne'
  have gGNK : Gamma ((n : ℝ) - ((i + j : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hNK).ne'
  have gGNKl : Gamma ((n : ℝ) - ((i + j : ℕ) : ℝ) - l) ≠ 0 := (Real.Gamma_pos_of_pos hNKl).ne'
  have hKl : ((i + j : ℕ) : ℝ) + l ≠ 0 := by positivity
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hrefl : Real.sin (π * l) / π = 1 / (Gamma l * Gamma (1 - l)) := by
    rw [Real.Gamma_mul_Gamma_one_sub l, one_div_div]
  rw [M_closed l hl0 hl1 h, hgxv, hgyv, he, hrefl]
  field_simp

/-- `1/(k+l) ≤ Γ(l) Γ(1-l) * (A n k - A n (k+1))` for `k < n`: the domination, with
`Γ(l) Γ(1-l) = π/sin(π l)`. -/
lemma dom_core (hl0 : 0 < l) (hl1 : l < 1) {n k : ℕ} (hk : k < n) :
    1 / ((k : ℝ) + l) ≤ Gamma l * Gamma (1 - l) * (A l n k - A l n (k + 1)) := by
  have h := T_le l hl0 hl1 n 0 k
  rw [T, if_pos (by omega), M, zero_add, Nat.cast_zero, zero_add] at h
  rwa [Real.Gamma_mul_Gamma_one_sub]

section
open Filter Topology

/-! ### The limit of the ratio -/

/-- The Γ-ratio `R_n(K) → 1` as `n → ∞` (Wendel squeeze). -/
lemma Rn_tendsto (hl0 : 0 < l) (hl1 : l < 1) (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => Gamma ((n : ℝ) + l) / Gamma (n : ℝ)
      * (Gamma ((n : ℝ) - K - l) / Gamma ((n : ℝ) - K))) atTop (𝓝 1) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- the upper envelope (N/(N-K-1))^l tends to 1
  have hUlim : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - K - 1)) ^ l) atTop (𝓝 1) := by
    have hd : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - K - 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (K + 1) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (K + 1)
      have h1 : Tendsto (fun n : ℕ => 1 - (K + 1) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      have h1' := h1.inv₀ (by norm_num)
      rw [inv_one] at h1'
      refine h1'.congr' ?_
      filter_upwards [hNat.eventually (eventually_gt_atTop (K + 1))] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hnz : (n : ℝ) ≠ 0 := hnpos.ne'
      rw [show (1 : ℝ) - (K + 1) / (n : ℝ) = ((n : ℝ) - K - 1) / (n : ℝ) by field_simp; ring,
        inv_div]
    have hcont : ContinuousAt (fun x : ℝ => x ^ l) 1 :=
      Real.continuousAt_rpow_const 1 l (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUlim ?_ ?_
  · -- eventually 1 ≤ Rn
    filter_upwards [hNat.eventually (eventually_gt_atTop (K + 1))] with n hn
    have hN : (0 : ℝ) < (n : ℝ) := by linarith
    have hNK : (0 : ℝ) < (n : ℝ) - K := by linarith
    have hNKl : (0 : ℝ) < (n : ℝ) - K - l := by linarith
    rw [div_mul_div_comm, one_le_div (by positivity)]
    have hg := g_mono l hl0 (a := (n : ℝ) - K - l) (b := (n : ℝ)) hNKl (by linarith)
    rw [show (n : ℝ) - K - l + l = (n : ℝ) - K by ring,
      div_le_div_iff₀ (by positivity) (by positivity)] at hg
    nlinarith [hg]
  · -- eventually Rn ≤ envelope
    filter_upwards [hNat.eventually (eventually_gt_atTop (K + 2))] with n hn
    have hN : (0 : ℝ) < (n : ℝ) := by linarith
    have hNK : (0 : ℝ) < (n : ℝ) - K := by linarith
    have hNKl : (0 : ℝ) < (n : ℝ) - K - l := by linarith
    have hNK1 : (0 : ℝ) < (n : ℝ) - K - 1 := by linarith
    have hGN := Real.Gamma_pos_of_pos hN
    have hGNK := Real.Gamma_pos_of_pos hNK
    have hA : Gamma ((n : ℝ) + l) / Gamma (n : ℝ) ≤ (n : ℝ) ^ l := by
      rw [div_le_iff₀ hGN, mul_comm]; exact Gamma_add_le l hl0 hl1 hN
    have hB : Gamma ((n : ℝ) - K - l) / Gamma ((n : ℝ) - K) ≤ 1 / ((n : ℝ) - K - 1) ^ l := by
      have hW := le_Gamma_add l hl0 hl1 (a := (n : ℝ) - K - l)
        (by linarith : 1 < (n : ℝ) - K - l + l)
      rw [show (n : ℝ) - K - l + l = (n : ℝ) - K by ring] at hW
      rw [div_le_div_iff₀ hGNK (by positivity), one_mul]; exact hW
    calc Gamma ((n : ℝ) + l) / Gamma (n : ℝ) * (Gamma ((n : ℝ) - K - l) / Gamma ((n : ℝ) - K))
        ≤ (n : ℝ) ^ l * (1 / ((n : ℝ) - K - 1) ^ l) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = ((n : ℝ) / ((n : ℝ) - K - 1)) ^ l := by
          rw [Real.div_rpow hN.le hNK1.le, mul_one_div]

end

/-! ### The ratio of Gamma functions -/

variable {l}

/-- `g(a) = Γ(a + λ) / Γ(a)` (paper Section 4). -/
noncomputable def gammaRatio (l a : ℝ) : ℝ := Real.Gamma (a + l) / Real.Gamma a

lemma gammaRatio_pos {a : ℝ} (h0 : 0 < l) (ha : 0 < a) : 0 < gammaRatio l a :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos ha)

/-- `g` is nondecreasing on `(0, ∞)` (paper, remark on `Γ` in Section 4). -/
theorem gammaRatio_monotoneOn (h0 : 0 < l) : MonotoneOn (gammaRatio l) (Set.Ioi 0) :=
  fun _ ha _ _ hab => g_mono l h0 ha hab

/-- Wendel's lower bound `(a + λ - 1)^λ ≤ g(a)` (paper, remark on `Γ` in Section 4); the
hypotheses hold for `a ≥ 1`. -/
theorem le_gammaRatio {a : ℝ} (h0 : 0 < l) (h1 : l < 1) (ha : 1 < a + l) :
    (a + l - 1) ^ l ≤ gammaRatio l a := by
  rw [gammaRatio, le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith)), mul_comm]
  exact le_Gamma_add l h0 h1 ha

/-- Wendel's upper bound `g(a) ≤ a^λ` (paper, remark on `Γ` in Section 4). -/
theorem gammaRatio_le {a : ℝ} (h0 : 0 < l) (h1 : l < 1) (ha : 0 < a) :
    gammaRatio l a ≤ a ^ l := by
  rw [gammaRatio, div_le_iff₀ (Real.Gamma_pos_of_pos ha), mul_comm]
  exact Gamma_add_le l h0 h1 ha

/-- `R_n(k) = g(n) / g(n-k-λ)` for `k < n` (paper, remark on `Γ` in Section 4). -/
theorem domRatio_eq_gammaRatio (h0 : 0 < l) (h1 : l < 1) {n k : ℕ} (h : k < n) :
    domRatio l n k = gammaRatio l n / gammaRatio l ((n : ℝ) - k - l) := by
  have hM := (M_eq_domRatio h0 h1 (i := 0) (j := k) (n := n) (by omega)).symm.trans
    (M_gamma l h0 h1 (i := 0) (j := k) (n := n) (by omega))
  rw [zero_add] at hM
  have hs := (sin_div_pi_pos h0 h1).ne'
  have hk : (k : ℝ) + l ≠ 0 := by positivity
  rw [mul_assoc] at hM
  have h2 := mul_left_cancel₀ hs hM
  rw [div_eq_iff hk] at h2
  rw [h2, gammaRatio, gammaRatio, sub_add_cancel, div_div_eq_mul_div, mul_div_assoc]
  field_simp

end HilbertPi.General
