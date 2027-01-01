# The Lean proof

This file says how the Lean proof follows `proof.md` and where it differs. Names are in the namespace `CutoffRuleCellularAutomatonDriven`. The modules named below lie in the folder `CutoffRuleCellularAutomatonDriven`. No theorem assumes a published result.

Throughout, a row has `n = m + 1` cells with `m ≥ 1`, numbered from `0` in Lean, the right wall is `1` except in the module `WallZero`, `a, b ∈ [0,1]`, and `κ = a + b − 1`. A row of the tables below names further conditions where the Lean theorem has them.

## 1. The main differences

**The return map (Lemmas 2 to 4).** `proof.md` studies the map `F_n` from one section state to the next and conjugates it to a shift by induction on `n`. Lean does not define `F_n`, `V`, `W` or `θ_n`. It works with a whole run of the row in the base order (`IsRun`): the bits `X t i` of cell `i` after `t` sweeps, with the first cell free whenever the second cell is `0`. A time at which the second cell is `0` is called a visit. If the row has at least three cells, then `innerRow` leaves out the first cell and puts the second cell at time `t` together with the later cells at time `t + 1`. This is again a run (`IsRun.inner`), one cell shorter, and visits of the two runs correspond (`IsRun.macro`). Induction on the number of cells gives:

- the return time `1 + v + y′` (`IsRun.nxt_eq`);
- the rule that the letter at the `m`-th visit after a visit is `1 − v` (`IsRun.shift_rule`), which is formula (1);
- that the state at a visit and the letters at that visit and the next `m − 1` visits determine each other (`IsRun.letters_det`, `IsRun.state_det`).

The word of a state then takes the place of `Θ_n`.

**The clock.** Lean does not state (3) and (4) for the `j`-th visit. It proves that a sweep from a state with second cell `1` lowers `c` by one (`clock_step_one`), and that a sweep from a state with second cell `0` raises `c` by one, whatever bit `v` it leaves in the first cell (`clock_step_zero`). The second fact is the telescoping of (3), read off from one step.

**The range of `ρ`.** The bound (5) is `rho_le`. That every value within the bound occurs is proved by counting, not by going back along an orbit: there are `2^(m+1)` admissible pairs (`card_admissible`), as many as states, and the map `x ↦ (w(x), ρ(x))` is injective (`pair_injective`).

**The transition formula.** Theorem 1(iii) is proved by induction on `t`, by looking at the first step (`kernel_pow`). `wordKernel a b J u w` is the product in (6), and `wordKernel_succ` is one step of the word process. For `J ≥ 1`, `clock_le_of_wordKernel_ne_zero` shows that `wordKernel a b J (w(x)) (w(y))` is `0` if `c(y) > c(x) + J`, so also if `2J + c(x) − c(y)` is negative. For `J = 0` the word process has not moved (`wordKernel_zero`), and this case is treated separately.

**Tail bounds.** Lean proves Corollary 4 as it is written, with Hoeffding's inequality (`comparison_exponential`). The proof of Proposition 7 does not use it. There Lean uses weaker bounds, which follow from Chebyshev's inequality and have the error terms `3m/h²` and `m/h²`. So the step `h` in Proposition 7 is a small multiple of `m`, not `m^(2/3)`.

**The normal limit (Lemma 5).** `proof.md` expands the logarithm of the density and uses Lindeberg's theorem. Lean computes the characteristic function of the logarithm of the density, which is a product over the letters, compares each factor with that of a normal law (`letterMean_sub`), and applies Lévy's convergence theorem from Mathlib (`tendsto_densityDist`). The case of bounded sums of squares, with `S → 0` included, follows by compactness (`densityDist_small`).

**Diagonalizability.** The argument with `f(X^{2m})` is the same, but Lean uses it for `|κ| = 1` as well.

**The case `a + b = 1`.** Lean does not use the minimal polynomial or the rank of `P^t`. For `0 < a < 1` it finds a vector for a Jordan chain of length `3m − 1` directly, and it shows that every generalized eigenvector for `±1` is a multiple of one eigenvector.

## 2. Table of the steps

"Proved" means that Lean proves the statement of the step. "Replaced" means that Lean proves something else that does the same work, or proves less than the text says. The entry says what.

### Section 1 of `proof.md`

| Step | Status | Lean |
|---|---|---|
| Updates of two different cells that are not neighbours commute | proved | `siteKernel_commute` |
| Passing from `KH` to `HK` | proved | `SameUpTo.rotate`: a block of updates without the first cell can be moved from the front to the end, with one bijection for all real `a`, `b` |
| Moving factors until `U_{i+1}` precedes `U_i` for all `i` | replaced | `sameUpTo_downTo` treats one cell at a time and reaches the order `n, n−1, …, 1`; `sameUpTo_of_perm` compares any two orders |
| Lemma 1, that is, Theorem 1(i) | proved | `exists_relabelling`, compared theorem `update_orders_conjugate` |
| Remark that such equivalences are known for deterministic maps | not a step | a remark on the literature |

### Section 2

| Step | Status | Lean |
|---|---|---|
| If `x_2 = 1` the sweep is deterministic, and `x_1` flips | proved | `rateKernel_base_one`, `sweep_base_zero` |
| If then the new `x_1` is `1`, `x_2` becomes `0` | proved | the field `second` of `IsRun`, for the runs given by `IsPath.isRun` |
| Lemma 2, the return time `1 + v + y′` | proved | `IsRun.nxt_eq`, with `IsRun.visit_nxt` and `nxt_between` for "next" |
| Lemma 2, `ρ(x) ≤ 2` | proved | `rho_le_two` |
| Lemma 3(i), `F_n` is a bijection | replaced | `F_n` is not defined. `IsRun.letters_det`, `IsRun.state_det` and `exists_section`: section states correspond to words, one to one |
| Lemma 3(ii), `F_2(v) = 1 − v` | replaced | `IsRun.macro_two` states it for runs of two cells |
| Lemma 3(iii), `F_n` in terms of `V` and `W`, and `F_{n−1} = V ∘ W` | replaced | `V` and `W` are not defined. `IsRun.inner`, `macro_step`, `IsRun.macro` and `IsRun.letter_succ` compare a run of `m + 2` cells, `m ≥ 1`, with the run `innerRow` of `m + 1` cells, in which the second cell at time `t` stands with the later cells at time `t + 1` |
| Lemma 4, the conjugacy to the shift `σ_m` | replaced | `θ_n` is not defined. `step_zero`: from a section state (`x_2 = 0`), the sweep that leaves `v` in the first cell turns the word `(w_0, …, w_{m−1})` into `(w_1, …, w_{m−1}, 1 − v)`. `letter_zero`: the first letter of a section state is its first cell |

### Section 3

| Step | Status | Lean |
|---|---|---|
| Formula (1) | proved | `IsRun.shift_rule` |
| Formula (2) | replaced | `rateKernel_base_zero`: from a state with `x_2 = 0`, the bit `v` is left in the first cell with probability `K(x_1, 1 − v)`. `wordKernel_succ` is the resulting recursion |
| `ρ` and `w` do not depend on the random choices | proved | `coordinates_of_path`, compared theorem `coordinates_deterministic` |
| Formulas (3) and (4) | replaced | `clock_step_one` and `clock_step_zero`, as described in Section 1 |
| `x ↦ (w(x), ρ(x))` is injective | proved | `coordinates_injective`, `pair_injective` |
| Formula (5): the values of `ρ` for the word `w` are `0, …, e(w)` | proved | `rho_le` for the bound and `exists_state` for the values, by counting |
| `0 ≤ c ≤ m`, both bounds attained | proved | `clock_le`, `exists_clock_zero`, `exists_clock_max` |
| Theorem 1(ii) | proved | compared theorems `coordinates_deterministic` and `coordinates_bijective` |
| Formula (6) | proved | the product is the definition of `wordKernel`, and `wordStep_pow` shows that it is the entry of the `J`-th power of the transition matrix `wordStep` of the word process. Lean does not build a probability space of paths |
| `{X_t = y} = {U_J = w(y)}`, and probability `0` without such a `J` | replaced | `kernel_pow`, by induction on `t`, proves the resulting formula, not an identity of events |
| Theorem 1(iii) | proved | `kernel_pow`, compared theorem `transition_formula` |
| Every step changes the class | proved | `kernel_pow_parity`, compared theorem `step_changes_class` |
| At `(1,1)`, `K` is the identity and every probability vector is stationary | proved | `letterKernel_one_one`, `vecMul_letterKernel_one_one` |
| `K^r → ϖ` and convergence of `P^t(x,y)` along one parity, for `(a,b) ∉ {(0,0),(1,1)}` | proved | `tendsto_letterKernel_pow`, `tendsto_kernel_pow` |
| `ν` is a probability measure on each class, for `(a,b) ∉ {(0,0),(1,1)}` | proved | `eqLaw_nonneg`, `sum_classWeight` |
| Formula (7) and `νP = ν`, for `(a,b) ∉ {(0,0),(1,1)}` | proved | `classWeight_step`, `eqLaw_vecMul` |
| `ϖ = (½,½)` and `ν = 2^{−m}` for `a = b < 1` | proved | `letterLaw_half`, `eqLaw_equal`, compared theorem `equilibrium_equal_rates` |
| At `(0,0)` the uniform weights sum to one on each class, and each class has `2^m` states | proved | `sum_classWeight_zero` transfers the sum from `a = b = ½`, then `card_clock_class` counts the states |
| Formula (7) and `νP = ν` at `(0,0)` | proved | `classWeight_step_zero` uses `sweep_bijective` and `kernel_pow_parity`, then `eqLaw_vecMul_zero` adds the two class laws |
| `d_x(t)` and `d_n(t)` are nonincreasing for `(a,b) ≠ (1,1)` | proved | `startDist_antitone`, `baseDist_antitone` |
| Other orders for `(a,b) ≠ (1,1)`: `d_x^π(t) = d_{h(x)}(t)`, and the maximum does not depend on the order | proved | `rateStartDist_relabel`, `rateWorstDist_relabel`, compared theorem `distance_of_order` |
| The example with `n = 2` and `a = b = ½` | proved | compared theorem `distance_example` |
| The example with `n = 2` and `a = b = p`, `0 < p < 1`: the distances `\|p − ½\| < ½` and `½` | proved | compared theorem `random_bit_orders`, with the distances written by `bitKernel` and `classLaw`. By `random_bit_case` these are the transition matrix and the equilibrium on the occupied class of the chain with `a = b = p` |
| For `a = b = p` with `0 < p < 1` the distance `d_n(t)` in the main claim is the same for every update order | proved | `worstDist_eq_baseDist`, there for `0 ≤ p < 1`, compared theorem `random_bit_orders` |
| Formula (7′): for every order the class given by the parity of `c^π` is the class given by the last cell | proved | `class_iff_last`, for every relabelling `h` of the order |
| For `a = b = ½` every state `y` is reached from every state `x`: `P^t(x,y) = 2^{−m}` for all `t ≥ 3m` of the right parity | replaced | `half_kernel_pos`: in the base order `P^t(x,y) ≠ 0` at the one time `t = 2m + c(x) − c(y)`. Lean carries this over to the other orders inside `class_iff_last` |
| Every sweep, in any order, flips the last cell | proved | `sweep_last`. `bitKernel_pow_last` is the consequence for `t` sweeps with random bits |
| For `a = b = p < 1` the equilibrium on the occupied class is the uniform law on the states whose last cell is that of the start, flipped `t` times, and `d_n(t)` is the distance in the main claim | proved | `arrivalLaw_eq_classLaw`, `rateWorstDist_eq_worstDist`, compared theorem `random_bit_case`, there for `0 ≤ p < 1` |
| The main claim is Theorem 2(i) for `a = b = p` | proved | compared theorem `cutoff_right_wall_one`. Lean derives it, like `cutoff_two_rates`, from the bound `baseDist_window` for the base order, with `worstDist_eq_baseDist` |

### Section 4

| Step | Status | Lean |
|---|---|---|
| `D_x(J)` | proved | `wordDistance` is half of the sum of the absolute differences. `wordDistance_eq` shows that for `κ ≠ 1` it equals `wordDist`, the sum of the positive parts of the differences |
| `ϖ^m` is stationary for the word process | proved | `wordLaw_stationary`, for `κ ≠ 1` |
| The claim `Σ_y Q(W,y) ≤ 1` | proved | `late_sum_le` |
| Proposition 3 (U) and (L) | proved | `startDist_le_wordDist`, `wordDist_le_startDist`, for `\|κ\| < 1`, so also when one rate is `1`; compared theorem `comparison_inequalities` |
| Corollary 4 | proved | `earlyWeight_le`, `lateWeight_le`, compared theorem `comparison_exponential`, for `(a,b) ∉ {(0,0),(1,1)}` |
| The bounds that Lean uses for Proposition 7 | replaced | Let `\|κ\| < 1`, `h ≥ 1` and let `J` be a natural number. `startDist_le_of_early`: `d_x(t) ≤ D_x(J) + 3m/h²` if `J ≤ J*_x(t) − h`. `wordDist_le_of_late`: `D_x(J) ≤ d_x(t) + m/h²` if `J ≥ J*_x(t) + h`. They take the place of Corollary 4 there |
| At most two values of `ρ` for each word and class | proved | `sum_class_le`, for `κ ≠ 1`, is the resulting bound `ν{y ∈ E : w(y) ∈ B} ≤ 2ϖ^m(B)` |
| Hoeffding's inequality | proved | `letterSum_hoeffding`, for the sum `\|W\|′` under `ϖ^m` with `κ ≠ 1`, one side at a time |

### Section 5, for `a, b < 1` and `(a, b) ≠ (0,0)`, and with `κ ≠ 0` from Lemma 5 on

| Step | Status | Lean |
|---|---|---|
| `φ` has mean `0` and second moment `1` under `ϖ` | proved | `letterSign_mean`, `letterSign_second` |
| `Kφ = κφ` | proved | `letterKernel_sign` |
| `K^r(u,w) = ϖ_w(1 + κ^r φ(u)φ(w))` | proved | `letterKernel_pow_density` |
| `M ≥ 1` and `μ_0 > 0` | proved | `one_le_signMax`, `signMin_pos`. Lean uses `M² = signMax a b` and `μ_0 = signMin a b` |
| The density of the word after `J` steps | proved | `wordKernel_density`, `wordDist_eq` |
| Lemma 5 | proved | `wordDist_profile`: for each `ε > 0` the difference is at most `ε` for all large `m`, all starts and all `J ≥ 0` |
| Lemma 5, the case `S → 0` with the bound `½(e^S − 1)^{1/2}` | replaced | `densityDist_small`, which treats all sums of squares up to a fixed bound together. Lean does not prove the bound `½(e^S − 1)^{1/2}` |
| Lemma 5, the case `S → ∞` | proved | `densityDist_large`: `D ≥ 1 − 4(1 + B)/S` for every `B ≥ max φ²` |
| Lemma 5, the case of a finite positive limit: expansion of `log Λ` and Lindeberg's theorem | replaced | `letterMean_sub`, `charFun_logLaw`, `tendsto_densityDist` |
| `E(1 − e^G)^+ = erf(√(S/8))` for `G ~ N(−S/2, S)` | replaced | `integral_normal` computes this mean from the integral. Lean does not prove that it is the total variation distance of `N(0,1)` and `N(√S,1)` |
| `ψ` is continuous on `[0,∞]` | proved | `normalDist_continuous`, `tendsto_normalDist` |
| Lemma 6 | proved | `biasSum_ratio` with `C_0 = stepConst a b`, `biasSum_bounds` |
| Proposition 7 | proved | `startDist_profile` |
| Proposition 7, `S_x(J_±)/S_x(J_0) → 1` | replaced | `biasSum_add` bounds the change over `j` steps from below by the factor `1 − jC_0/m` |
| Proposition 7, uniform continuity of `v ↦ ψ(e^v)` | replaced | `normalDist_ratio`: if `η ≥ 0` and `S ≤ (1 + η)S′`, then `ψ(S) ≤ ψ(S′) + η` |

### Section 6, for `a, b < 1`, `(a, b) ≠ (0,0)` and `κ ≠ 0`

From the row on `S_x(J) = m g(J/m)` on, except for Theorem 2(i), the rates are `a = b = p` with `0 < p < 1`, `p ≠ ½`, and `q = |2p − 1|`.

| Step | Status | Lean |
|---|---|---|
| Formula (8) | replaced | `biasSum_bounds` with `rpow_time`, used inside `baseDist_window` with one-sided bounds and constants of its own |
| Choice of `θ_+`, `θ_−` and the bound for all `n` | proved | `baseDist_window` for the base order. `window_of_bounds` treats the finitely many short rows, with `exists_baseDist_le` for the existence of the mixing time |
| `\|n log n − m log m\| ≤ 1 + log n ≤ 2n` | replaced | `mul_log_succ`: the difference is between `0` and `n` |
| Theorem 2(i) | proved | compared theorems `cutoff_two_rates` and, for random bits, `cutoff_right_wall_one` |
| `S_x(J) = m g(J/m)` for `a = b = p` | proved | `biasSum_half` |
| `g` is continuous, nonincreasing and linear between integers | replaced | `profile_antitone`, and `profile_sub` for the difference of two values at distance less than `1`. Lean does not state the linear interpolation |
| `\|log g(y) − log g(y′)\| ≤ q^{−2}\|y − y′\|` | replaced | `profile_ratio`: `g(y) ≤ (1 + (1 − q²)q^{−4}d) g(y + d)` for `0 ≤ d < 1` |
| Replacing `⌊J*⌋` by `J*`, and the case `J* < 0` | proved | inside `startDist_bit_profile` |
| `sup_{x,t}\|d_x(t) − ψ(m g(J*_x(t)/m))\| → 0` | proved | `startDist_bit_profile` for the base order, compared theorem `random_bit_profile_every_start` for every order and relabelling |
| The approximating function `ψ(m g(J*_x(t)/m))` attains its maximum over `x` at `c(x) = m` | proved | inside `baseDist_profile`, which uses it to approximate the largest distance `d_n(t)` |
| Theorem 2(ii) | proved | `baseDist_profile`, compared theorem `random_bit_profile` |
| `m log m/ℓ + θm ≥ 0` exactly when `m ≥ q^θ`, so `t_n(θ)` is read as `0` for at most finitely many `n`, which does not affect the limit points | replaced | `windowTime` is the integer part as a natural number, so it is `0` where the number is negative. Inside `tendsto_window_sub` Lean shows that the number is nonnegative for all large `m`, and the limit there needs no more. Lean does not state the condition `m ≥ q^θ` |
| `g(y) = q^{2y}η({y})` | proved | `profile_eq_ripple` |
| `d_n(t_n(θ)) = ψ(q^{θ−1/2}η({y_n})) + o(1)` | proved | `tendsto_window_sub`, with the number `windowPhase` instead of `y_n`, from which it differs by at most `1/m` for large `m`. `mul_profile_phase` is the exact formula at that number |
| `η` is continuous on `ℝ/ℤ` | proved | `ripple_continuous`, `ripple_zero`, `ripple_one` |
| The points `y_n mod 1` are dense | replaced | Lean proves this for the number `windowPhase` of the row above, in which the time is not rounded: by `frequently_fract` with `tendsto_windowPhase` its fractional part lies in `[f, f + e)` for infinitely many `m`, whenever `0 ≤ f < f + e ≤ 1`. Lean does not state it for `y_n` |
| Strict concavity of `log η` | replaced | `one_le_ripple` on `[0,1]` and `ripple_le` everywhere are proved by elementary inequalities. Lean does not prove strict concavity |
| The maximum `H` of `η` at `f*`, and `H > 1` | proved | `ripple_le`, `ripple_top`, `one_lt_oscillation` |
| `ψ` is increasing, so the limit points fill an interval of positive length | proved | `normalDist_lt` for arguments `≥ 0`, `limit_interval_pos` |
| Theorem 2(iii) | proved | `baseDist_limit_points`, compared theorem `random_bit_limit_points` |

### Section 7

The rows down to Theorem 3(i) are for `κ ≠ 0`. The rows after it are for `κ = 0`, that is, `a + b = 1`, and the steps on the late pair, the minimal polynomial, the rank and the eigenvalues `±1` are for `0 < a < 1`.

| Step | Status | Lean |
|---|---|---|
| `P` is invertible for `κ ≠ 0` | proved | `siteKernel_det_ne_zero`, `rateKernel_det_ne_zero`, `complexKernel_isUnit`. Lean shows that the determinants are not `0` and does not compute them |
| The case `\|κ\| = 1` with `P^{4m} = I` or `P^{2m} = I` | replaced | the general argument covers it. Lean does not prove these two identities |
| `K^r = Π + κ^r(I − Π)` | proved | `letterKernel_pow`, for `κ ≠ 1` |
| `P^{t_0+2mk}(x,y)` is a combination of the sequences `κ^{jk}`, `0 ≤ j ≤ m` | proved | `entry_polynomial`, for `t_0 ≥ m` |
| `f(P^{2m}) = 0` | proved | `base_annihilated`, `sweep_annihilated`. The polynomial has one factor for each element of the set `{κ^0, …, κ^m}` |
| `f(X^{2m})` has distinct roots, so `P` is diagonalizable with `λ^{2m} = κ^j` | proved | `rootPoly_separable`, `isDiagonalizable_of_rootPoly`, `pow_mem_of_rootPoly` |
| Formula (9) and the coefficient of `κ^R` | replaced | `exists_linear_coeff`: if `κ ≠ 1`, this coefficient is not `0` for some start. The formula for `P^{2mR}(x,x)` is used inside the proof of `kappa_mem_spectrum`. Lean does not prove that the coefficient is positive for every start when `ϖ_0, ϖ_1 > 0` |
| `κ` is an eigenvalue of `P^{2m}`, for `0 < \|κ\| < 1` | proved | `kappa_mem_spectrum` |
| Theorem 3(i) | proved | `diagonalizable_all_orders`, compared theorem `sweep_diagonalizable` |
| `K^r = K` for `r ≥ 1` if `κ = 0` | proved | `letterKernel_balanced`: the entries of `K^r` are `ϖ_w` for every `r ≥ 1` |
| `P^t(x,y) = ν(y)` on the class and `d_n(t) = 0`, for `t ≥ 3m − 1` | proved | `kernel_pow_balanced`, `baseDist_balanced` |
| `ν > 0` for `0 < a < 1` | proved | `eqLaw_pos` |
| `P^{t+2} = P^t` for `t ≥ 3m − 1` | proved | `complex_pow_add_two` |
| The pair with `P^{3m−2}(x,y) = 0`, and `d_n(3n − 5) > 0` | proved | `exists_late_pair`, `baseDist_late` |
| The minimal polynomial of `P` and the exponent of `X` in it | replaced | `largest_block` proves with vectors that the longest Jordan chain at `0` has length `3m − 1`. Lean says nothing about the minimal polynomial |
| `P^t` has rank `2`, with the left eigenvectors `ν` and `ν\|_{E_0} − ν\|_{E_1}` | replaced | `eigenvalue_balanced`, `signVector_eigen` (right eigenvectors `s^{c(x)}`, `s = ±1`), `mulVec_eq_of_generalized`, `rootMultiplicity_eq_one`, `simple_root`. Lean does not prove the rank or the left eigenvector for `−1` |
| Theorem 3(ii) | proved | compared theorem `balanced_rates` |

### Section 8, for one rate `1` and the other one `κ`, `0 < κ < 1`

| Step | Status | Lean |
|---|---|---|
| `ϖ_{u*} = 1`, `ϖ_{1−u*} = 0` | proved | `exists_absorbing` |
| Formula (10) | proved | `letterKernel_absorbing` |
| `ν(y) = 1` if `w(y) = w*`, and `ν(y) = 0` otherwise | proved | `eqLaw_absorbing` |
| Exactly two such states, with `ρ = 0` and `ρ = 1`, one in each class | replaced | `exists_absorbing_state` and `absorbing_unique`: each class contains exactly one. The values of `ρ` occur only inside the proof |
| `d_x(t) = 1 − P^t(x,y)` for the state `y` with `w(y) = w*` and `c(y) ≡ c(x) + t mod 2` | proved | `startDist_absorbing` |
| Formula (11), and `d_x(t) = 1` if `J < 0` | proved | `startDist_absorbing_product`, `startDist_absorbing_early` |
| `1 − Π(1 − s_i) ≤ Σ s_i` for `s_i ∈ [0,1]` | proved | `one_sub_prod_le` |
| Upper bound | proved | `baseDist_absorbing_le` |
| Lower bound | proved | `le_startDist_absorbing`, for every start with all letters `1 − u*`; `le_baseDist_absorbing` |
| The explicit bounds for `t_ε(n)` with `log(m/ε)` and `log(m/A)` | replaced | `baseDist_absorbing_window` proves `\|t_ε(n) − 2n log n/log(1/κ)\| ≤ Cn` with some constant `C` that depends on `a`, `b` and `ε` |
| Theorem 4 | proved | compared theorems `absorbing_rate_bounds` and `cutoff_absorbing_rate` |
| All rates | proved | compared theorem `rate_cases` |

### Section 9

These remarks support no compared theorem.

| Remark | Status | Lean |
|---|---|---|
| The decay time `t_rel` of the modulus `\|κ\|^{1/(2(n−1))}`, for `0 < \|κ\| < 1` | proved | `relaxationTime`, `modulus_rpow` |
| Two rates below `1`, `0 < \|κ\| < 1`: mixing at `(½ + o(1)) log n · t_rel` | proved | `mixing_two_rates`, for each fixed `ε ∈ (0,1)` |
| One rate `1`, the other one in `(0,1)`: mixing at `(1 + o(1)) log n · t_rel` | proved | `mixing_absorbing`, for each fixed `ε ∈ (0,1)` |
| "as for `n` independent bits" | not a step | a comparison with a known fact about another chain. Lean does not treat that chain |
| The pairs `(¾,¾)` and `(1,½)` | proved | `same_relaxation_different_cutoff`: both have the same `κ`, and for each `ε ∈ (0,1)` the ratio of the mixing times tends to `2` |
| The explanation by sums of squares and single letters | not a step | an informal reading of Lemma 5 and of (11) |
| No modulus below `1` for `\|κ\| = 1` | proved | `norm_eigenvalue_eq_one` |
| The example with `a = 1`, `b = ½` | replaced | For a start with `w = 1^m`, `startDist_all_wrong` gives the probability of the equilibrium state as a product if `J ≥ 0`, and `startDist_absorbing_early` gives the distance `1` if `J < 0`. `late_example`: from the start with `w = 1^m`, `ρ = 1` the distance at the time `⌊1.5 m log₂ m⌋` tends to `1` |
| The formulas of Prosen and Buča | not a step | a comparison with the literature. Lean does not contain their equations |
| Right wall `0`: `u_{j+m} = v_j` and the return time `1 + u_{j+1} + u_{j+m}` | proved | `IsRunZero.shift_rule`, `IsRunZero.return_time` |
| Right wall `0`: (4) does not extend | replaced | `right_wall_zero_times`: two runs of two cells with the same start and the same state at the second return, but with different return times. Lean proves nothing about longer rows here |
| Right wall `0`: the product formula does not extend | proved | `right_wall_zero_transition`, for every update order, `a, b ∈ [0,1]` and `a < 1`: for every integer function `c` of the states there are `t`, `x`, `y` such that `P^t(x,y) ≠ 0` although no integer `J ≥ 0` satisfies `t + c(y) = 2J + c(x)`. The formula would give `0` there, whatever the words and the matrix `K` are. The matrix `P` of the chain with right wall `0` is `rateKernelZero` |

## 3. Examples for the hypotheses

`Sanity.lean` shows for each compared theorem with hypotheses that they can hold together. Such an example covers the leading hypotheses of the statement, those before its first conclusion or existential quantifier. Two theorems with the same leading hypotheses therefore share an example.

- `random_bit_profile` and `random_bit_profile_every_start` both begin with a real `p`, `0 < p`, `p < 1`, `p ≠ 1/2`, a real `δ` and `0 < δ`, and then say that some `M` exists. The example for both is `Sanity.random_bit_profile_nonvacuous`, with `p = 1/3` and `δ = 1`.
- The two theorems differ after `M`. The second one there quantifies over update orders, relabellings of them, starts and times. That this range is not empty is a separate example, `Sanity.random_bit_profile_every_start_nonvacuous`: two cells, the order that updates cell `1` first, the relabelling `flipSecond` of it, the start with both bits `0`, and the time `1`. It says nothing about the size of `M`.
- `letter_chain` and `rate_cases` have the same leading hypotheses too, and either of `Sanity.letter_chain_nonvacuous` and `Sanity.rate_cases_nonvacuous` is an example for both.
