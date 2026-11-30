# HilbertPi: a Lean 4 proof of Hilbert's inequality, `‖H‖ ≤ π`

[![Lean Action CI](https://github.com/troyjlee/hilbert-pi/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/troyjlee/hilbert-pi/actions/workflows/lean_action_ci.yml)

A machine-checked proof of **Hilbert's inequality** — the spectral norm of the
Hilbert matrix `H[i,j] = 1/(i+j+1)` on `ℓ²(ℕ)` is at most `π` — following the
combinatorial proof in *A Combinatorial Proof of Hilbert's Inequality*
(`../monthly.tex`): an explicit Hankel majorant `M_n` built from central
binomial coefficients with exact Perron eigenvector `x_i = C(2i,i)/4^i`.

As far as we know this is the first formalization of Hilbert's inequality in
any proof assistant.

## Main results (`HilbertPi/Main.lean`)

* `half_hilbert_bound` — the bilinear form of the half-Hilbert matrix `T n`
  (entries `1/(i+j+1/2)` above the anti-diagonal) is bounded by `π‖u‖‖v‖`,
  for every finite size `n`.
* `hilbert_inequality_finite` — Hilbert's inequality for finitely supported
  sequences: `∑_{i,j<N} u_i v_j/(i+j+1) ≤ π √(∑u²) √(∑v²)`.
* `hilbert_summable`, `hilbert_inequality_l2`, `hilbert_inequality_l2'` —
  the `ℓ²` statement: for `f, g ∈ lp (fun _ : ℕ => ℝ) 2` the double series
  converges absolutely and `|∑'_{i,j} f i * g j / (i+j+1)| ≤ π ‖f‖ ‖g‖`.

## Schur's theorem, general `λ` (`HilbertPi/General/`)

The sharpening to `‖H_λ‖ ≤ π csc(πλ)` for the matrix `H_λ[i,j] = 1/(i+j+λ)`,
`0 < λ < 1` (paper Section 4):

* `HilbertPi.General.half_hilbert_bound_general` — for every `n`, the bilinear
  form of `T λ n` is bounded by `(π / sin(πλ)) ‖u‖ ‖v‖`.
* `HilbertPi.General.schur_inequality_finite` — the finitely-supported Schur
  inequality `∑_{i,j<N} u_i v_j /(i+j+λ) ≤ π csc(πλ) √(∑u²) √(∑v²)`.
* `HilbertPi.General.schur_summable`, `HilbertPi.General.schur_inequality_l2`,
  `HilbertPi.General.schur_inequality_l2'` — the `ℓ²` statement: for
  `f, g ∈ lp (fun _ : ℕ => ℝ) 2` the double series converges absolutely and
  `|∑'_{i,j} f i * g j / (i+j+λ)| ≤ π csc(πλ) ‖f‖ ‖g‖`.

Here the sequences are `gx i = ∏_{t<i}(t+λ)/(t+1)` and its dual `gy`; the only
analytic input is Euler's product for the sine (`Real.tendsto_euler_sin_prod`), which
supplies the entrywise domination in place of Wallis's product, its case `λ = 1/2`. The
eigenvector, telescoping and embedding steps follow the `λ = 1/2` warm-up, and the Schur
test is shared with it; the convolution identity needs a different argument, since its two
factors differ. The Γ function is not used (`General/Gamma.lean` relates the proof to it).

## The extremal property of `M n` (`HilbertPi/Extremal.lean`)

Let `B[i,j] = h (i+j)` be a real `n × n` Hankel matrix of spectral norm at most
`1` whose entries below the anti-diagonal are nonnegative. The other entries may
have any sign.

* `sum_profile_le` — the first-row sum of `B` is at most Landau's constant
  `∑_{m<n} x_m²`.
* `sum_profile_eq_iff` — equality holds if and only if `B = M n`.
* `isGreatest_landau` — the bound is the greatest first-row sum (`IsGreatest`).
* `norm_majorant` — `‖M n‖ = 1` for `n ≥ 1`.
* `exists_neg_tail` — for `n = 2` the sign condition cannot be dropped.

When the entries below the anti-diagonal are zero, the bound is a matrix form of
a theorem of Landau (1913) on coefficient sums of bounded analytic functions.
The spectral norm is Mathlib's operator norm on Euclidean space.

## Structure of the proof

| File | Content | Paper reference |
|---|---|---|
| `Sequence.lean` | `x i = C(2i,i)/4^i`, ratio identity, and the Wallis bound `1/π ≤ (m+1/2) x_m²` via Mathlib's `Real.Wallis.W_le` | eq. (4), Lemma 8 |
| `Convolution.lean` | `∑_{i≤m} x_i x_{m-i} = 1`, by a discrete form of the generating-function argument | Proposition 3 |
| `EigenMatrix.lean` | the majorant `M n` and the exact eigenvector identity `M n x = x`; Gosper telescoping; closed form of the entries | Theorem 4, Lemma 6, Corollary 7 |
| `Extremal.lean` | `M n` is the unique maximizer of the first-row sum among real Hankel matrices of spectral norm at most 1 with nonnegative entries below the anti-diagonal; `‖M n‖ = 1` | Proposition `extremal`, Theorem 4 |
| `Domination.lean` | entrywise bound `T n ≤ π • M n` and the row bound `∑_j T n i j x_j ≤ π x_i` | Theorem (domination) |
| `SchurTest.lean` | the finite Schur test for symmetric nonnegative kernels | Lemma 2 |
| `MatrixNorm.lean` | the norm of a finite or infinite matrix; domination; the eigenvector bound with equality and attainment | Section 2 |
| `WarmUp.lean` | the displayed forms of Section 3, and the agreement of the norms used here | Sections 2–3 |
| `NotAttained.lean` | equality in the eigenvector bound; the norm of `H_λ` is attained if and only if `λ < 1/2` | Section 5 |
| `HalfHilbert.lean` | the `2 × 2` example; `‖T n‖ < π` and `‖T n‖ → π`; sections | Sections 3, 6 |
| `Main.lean` | assembly: finite, finitely-supported, and `ℓ²` statements | Corollaries 10–11 |
| `General/*.lean` | the same pipeline for general `λ` | Section 4 |
| `General/Euler.lean` | `u_m = (m+λ) x_m y_m` decreases to `sin(πλ)/π`, by Euler's product for the sine; `x_m ≤ (m+1)^{λ-1}`, by Bernoulli's inequality | Section 4 |
| `General/DomRatio.lean` | the ratio `R_n(k)` as a product; its monotonicity, rate and limit | Section 4 |
| `General/Gamma.lean` | the sequences and `R_n(k)` in terms of the Γ function; Wendel's inequalities | Section 4 |
| `General/L2.lean` | lifting a finitely-supported bilinear bound to `ℓ²`, once and generically in the constant | Corollaries 10–11 |
| `General/Sharp*.lean` | `ℓ²` sharpness: attained for `λ < 1/2`, approached for `λ ≥ 1/2` | Section 5 |
| `General/Eigenvector.lean` | the eigenvector identity `H_λ x = π csc(πλ) x` for every `0 < λ < 1`, by telescoping and Euler's product | Section 5 |
| `General/Beta.lean` | generating functions; the Beta sum, with Gauss's value of `‖x‖²` | Sections 4–5 |
| `General/AsPrinted.lean` | the statements of Section 4 in the form in which they are printed | Section 4 |
| `TextClaims.lean` | claims made in passing: Hilbert's inequality as `‖H‖ ≤ C`, the displays inside the proofs, Wallis's product, the hypergeometric formulas, `‖T_{n,λ}‖ → ‖H_λ‖` | Sections 2–6 |
| `General/OpNorm.lean` | the norm `‖H_λ‖` itself, and the two theorems `‖H_λ‖ = π csc(πλ)`, `‖H_λ‖ = π` | Section 5 |

The only analytic input to `half_hilbert_bound` is Wallis's product, used through Mathlib's
`Real.Wallis.W_le : W k ≤ π/2`; everything else is finite `Finset` algebra.
No limits or filters appear in its proof.

## Paper ↔ Lean cross-reference

Each numbered result of *A Combinatorial Proof of Hilbert's Inequality* and its
Lean counterpart. Warm-up (`λ = 1/2`) names are in namespace `HilbertPi`;
general-`λ` names are in `HilbertPi.General`.

`PaperCheck.lean` restates every clause of every numbered result in the article's own
form and proves it from the library, so that the build checks the match.

| Paper | Statement | Lean (`λ = 1/2`) | Lean (general `λ`) |
|---|---|---|---|
| Section 2 | the norm of a finite or infinite matrix | `matNorm` | `matNorm` (shared) |
| Section 2 | for finite matrices: operator norm, largest absolute eigenvalue | `matNorm_eq_specNorm`, `isGreatest_abs_eigenvalue` | — |
| Section 2 | the supremum over all of `ℓ²` is the same | `matNorm_eq_sSup_l2` | `matNorm_eq_sSup_l2` (shared) |
| Lemma (domination) | `0 ≤ A ≤ B ⟹ ‖A‖ ≤ ‖B‖` | `matNorm_mono` | `matNorm_mono` (shared) |
| Lemma (eigenvector bound) | `B x ≤ θ x ⟹ ‖B‖ ≤ θ` | `matNorm_le_of_subeigenvector`; finite form `schur_test` | shared |
| Lemma (eigenvector bound) | `B x = θ x`, `x ∈ ℓ²` `⟹ ‖B‖ = θ`, attained | `matNorm_eq_of_eigenvector` | shared |
| eq. (ratio) | `x` as a product; strictly decreasing | `x_eq_prod`, `x_strictAnti` | — |
| Prop. (convolution) | `∑_i x_i x_{m-i} = 1`; in integers, `4^m` | `conv`, `conv_centralBinom` | `conv` |
| Theorem (eigenvector) | `M x = x` | `eig` | `eig` |
| Theorem (eigenvector) | `‖M_n‖ = 1` | `matNorm_M`, `norm_majorant` | `matNorm_M` |
| Prop. (`extremal`) | first-row sum `≤ ∑ x_m²` | `sum_profile_le` | — |
| Prop. (`extremal`) | equality iff `B = M_n` | `sum_profile_eq_iff` | — |
| Prop. (`extremal`) | the bound is attained | `isGreatest_landau` | — |
| after Prop. (`extremal`) | the 2×2 example | `matNorm_signMatrix`, `signMatrix_first_row`, `landau_two` | — |
| after Prop. (`extremal`) | `∑_{m<n} x_m² ~ (1/π) log n` | `tendsto_landau_div_log` | — |
| Lemma (Gosper) | telescoped correlation sum | `gosper` | `gosper` |
| Corollary (closed form) | entries of `M`; positive, or zero below the anti-diagonal | `M_closed` / `A_sub_A`, `M_pos`, `M_eq_zero` | `M_closed` / `A_sub_A`, `M_pos`, `M_eq_zero` |
| Lemma (Wallis) / Lemma (Euler) | `(m+½) x_m²` strictly decreases to `1/π`; `(m+λ) x_m y_m` strictly decreases to `sin(πλ)/π` | `wallis`, `one_div_pi_le_u` | `gu_strictAnti`, `tendsto_gu`, `sin_div_pi_le_gu` |
| Lemma (Euler) | `x_m ≤ (m+1)^{λ-1}` | — | `gx_le_add_one_rpow` |
| Theorem (domination) | `M_n = (sin(πλ)/π) R_n(k)/(k+λ)`; `R_n ≥ 1`, decreasing, bounded, `→ 1` | — | `M_eq_domRatio`, `one_le_domRatio`, `domRatio_succ_lt`, `domRatio_le`, `tendsto_domRatio` |
| Theorem (domination) | `M_n[i,j] ≥ u_{n-1}/(k+λ) ≥ (sin(πλ)/π)/(k+λ)` | `u_div_le_M` | `gu_div_le_M`, `sin_div_pi_div_le_M` |
| Theorem (domination) | `M_n[i,j]` is strictly decreasing in `n > i + j` | — | `M_succ_lt`, `M_strictAntiOn` |
| Theorem (domination) | `T ≤ (π csc πλ) M` | `T_le_pi_mul_M`, `one_div_pi_mul_T_le_M` | `T_le` |
| Section 4, Γ function | `R_n(k) = g(n)/g(n-k-λ)`, `g(a)=Γ(a+λ)/Γ(a)` nondecreasing; Wendel's inequalities | — | `domRatio_eq_gammaRatio`, `gammaRatio_monotoneOn`, `le_gammaRatio`, `gammaRatio_le` |
| Corollary / Theorem | `‖T_{n,λ}‖ ≤ π csc(πλ)` | `half_hilbert_bound`, `matNorm_T_le` | `half_hilbert_bound_general`, `matNorm_T_le` |
| Theorem (`main`) | `‖H_λ‖ ≤ π csc(πλ)`; `H_λ ≤ H_{1/2}` | — | `matNorm_hilbert_le`, `hilbert_le_hilbert_half` |
| end of Section 3 | `‖T_n‖ < π`, with limit `π` | `matNorm_T_lt_pi`, `tendsto_matNorm_T` | — |
| Corollary / Theorem | Hilbert/Schur inequality | `hilbert_inequality_finite` | `schur_inequality_finite` |
| — | `ℓ²` statement `‖H‖ ≤ π` | `hilbert_inequality_l2` | `schur_inequality_l2` |
| Section 2 | the norm `‖H_λ‖` as a real number | — | `opNorm`; `HilbertPi.matNorm_hilbert` |
| Prop. (`exact-eig`) | eigenvector identity `H_λ x = θ x`, for every `0 < λ < 1` | — | `hasSum_gx_div`, `eigen_identity` |
| proof of Prop. (`exact-eig`) | `(a+1-λ) F(a+1) = a F(a)`; `F(i+λ) = F(λ) x_i`; `F(N) = 1/(N y_N)`; the constant | — | `rowSum_add_one`, `rowSum_add_self`, `rowSum_natCast`, `rowSum_self` |
| Prop. (`exact-eig`) | Rayleigh quotient of `x` equals `π csc(πλ)` | — | `schur_norm_attained` |
| Prop. (`exact-eig`) | `‖H_λ‖ = π csc(πλ)` for `λ < 1/2` | — | `opNorm_eq_csc` |
| Prop. (`exact-eig`) | the norm is *attained* on `ℓ²` | — | `schur_norm_attained_l2` |
| Thm. (`sharp-large`) | `‖H_λ‖ ≤ π` for `λ ≥ 1/2` | — | `hilbert_le_pi_finite` |
| Thm. (`sharp-large`) | lower bound `π ≤ ‖H_λ‖`, for every `λ > 0` for which the form has a finite bound | — | `pi_le_opNorm` |
| Thm. (`sharp-large`) | `‖H_λ‖ = π` for `λ ≥ 1/2` | — | `opNorm_eq_pi` |
| Section 5 | the value of `‖H_λ‖` for every `λ > 0`, in the norm of Section 2 | — | `HilbertPi.matNorm_hilbert_eq_csc`, `HilbertPi.matNorm_hilbert_eq_pi` |
| Section 2 | Hilbert's inequality with constant `C` is the statement `‖H_λ‖ ≤ C` | — | `HilbertPi.matNorm_hilbert_le_iff` |
| Section 4 | `‖T_{n,λ}‖ → ‖H_λ‖` | — | `tendsto_matNorm_T` |
| Section 5, proof | `π - ⟨u, H_λ v⟩ ≥ ½ ∑ H_λ[i,j] w_i w_j (u_i/w_i - v_j/w_j)²` for `λ ≥ 1/2` | — | `half_tsum_defect_le` |
| Section 5, remarks | `‖x‖² = ₂F₁(λ,λ;1;1)`; `F(a) = (1/a) ₂F₁(λ,a;a+1;1)` | — | `tsum_gx_sq_eq_hypergeometric`, `rowSum_eq_hypergeometric` |
| Section 5 | never attained for `λ ≥ 1/2` | — | `HilbertPi.l2Form_hilbert_lt_pi`, `HilbertPi.hilbert_inequality_l2_strict` |
| Section 5 | attained if and only if `λ < 1/2` | — | `HilbertPi.hilbert_attained_iff` |
| Section 5, first remark | `‖x‖² = Γ(1-2λ)/Γ(1-λ)²` | — | `hasSum_gx_sq` |

**The norm** (`HilbertPi/General/OpNorm.lean`). `opNorm λ` is the norm of `H_λ` as
a real number, by the definition of Section 2: the supremum of the bilinear form over
*finitely supported* unit vectors,

```
opNorm λ = sSup { ∑_{i,j<N} u_i v_j /(i+j+λ) : ∑_{i<N} u_i² = ∑_{j<N} v_j² = 1 }.
```

Upper bounds on it come from `schur_inequality_finite` and `hilbert_le_pi_finite`
directly. For `λ < 1/2` the lower bound comes from the `ℓ²` Rayleigh estimate
through `lt_opNorm_of_tsum`, which truncates an `ℓ²` test vector to a finitely
supported one (the terms are nonnegative, so a square truncation
`range N ×ˢ range N` eventually exceeds any bound below the total). For `λ ≥ 1/2`
the test vectors are finitely supported from the start.

**Sharpness, `0 < λ < 1/2`** (`Sharp.lean`, `OpNorm.lean`): the square-summable
eigenvector `gx λ` satisfies `∑' j, gx_j/(i+j+λ) = π csc(πλ) · gx_i`
(`hasSum_gx_div`, `eigen_identity`) and has Rayleigh quotient `π csc(πλ)` (`schur_norm_attained`);
hence `opNorm_eq_csc : opNorm λ = π / sin (π λ)`. The constant is moreover
*attained*: `schur_norm_attained_l2` states that `π csc(πλ)` is the greatest
value of the `ℓ²` bilinear form at unit vectors (`IsGreatest`), and
`matNorm_hilbert_attained` that it is realized at `gx λ / ‖gx λ‖`. The identity holds for every `0 < λ < 1`
(`Eigenvector.lean`): the row sums of `H_λ x` satisfy the recurrence of `x` by
telescoping, and the constant comes from monotonicity and Euler's product for the
sine, without integrals or the Γ function. The decay bound `gx_le_add_one_rpow` gives
the square-summability.

**Sharpness, `λ ≥ 1/2`** (`SharpLarge.lean`, `OpNorm.lean`): here the norm is
*not* attained (`NotAttained.lean`, below) and equals `π` —
`opNorm_eq_pi : opNorm λ = π`, from

* `hilbert_le_pi_finite` — the upper bound, by entrywise domination
  `1/(i+j+λ) ≤ 1/(i+j+1/2)` from the `λ = 1/2` case;
* `pi_le_opNorm` — the lower bound, valid for every `λ > 0` for which the form has a finite
  bound (a hypothesis, `FiniteBound`).

The lower bound follows the paper's proof. It tests the form on the truncated
central binomial vector `(x_0, …, x_{n-1})`, where the convolution identity bounds
`∑_{k<n} 1/(k+λ)` by the form (`sum_inv_le_bilin`), which is at most
`‖H_λ‖ ∑_{m<n} x_m²` (`bilin_le_opNorm_mul`), and then compares the
two divergent sums using Wallis's limit (`exists_inv_ge_x_sq`).

**Attained if and only if `λ < 1/2`** (`NotAttained.lean`): for `λ ≥ 1/2` the
sequence `x` satisfies `∑_j x_j/(i+j+λ) ≤ π x_i`, directly from the finite row
bound. If `⟨u, H_λ v⟩ ≥ π` for unit vectors `u, v ∈ ℓ²`, then equality holds in the
Schur test, so `u` and `v` are multiples of `x` (`eq_mul_of_le_l2Form`); but `x` is
not square-summable. `hilbert_attained_iff` states the equivalence, and
`hilbert_inequality_l2_strict` is the strict inequality in Mathlib's `ℓ²`.

`SharpLarge.lean` also keeps the earlier, independent lower bound
`norm_ge_pi_sharp`, which uses the `μ < 1/2` eigenvectors as test vectors, the
perturbation identity `∑ H_μ = ∑ H_λ + (λ-μ)E`, the *factored* error bound
`E ≤ D²` (`E_le_D_sq`), and the divergence of `‖x(μ)‖²` as `μ ↑ 1/2`
(`norm_sq_unbounded`). `opNorm_eq_pi` no longer depends on it.

## Building

```
lake exe cache get   # fetch Mathlib build cache
lake build
```

`Test.lean` contains the axiom audit and numeric sanity checks of `M₄` against
the values printed in the paper (`175/256, 35/128, 7/32, 5/16`). It is a default
target, so `lake build` runs it. Each `#print axioms` is wrapped in
`#guard_msgs`, which turns the diagnostic into an assertion: if any audited
declaration ever depends on an axiom beyond `propext`, `Classical.choice` and
`Quot.sound` — `sorryAx` in particular — the build fails.
