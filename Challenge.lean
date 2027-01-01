/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Parity-class cutoff for sequential Rule 54 with right wall 1 and biased random bits at the left end

A row of `n = m + 1 ≥ 2` cells holds one bit in each cell. The update of a cell flips it if and only if at least one of
its two neighbours is `1`. A sweep updates every cell once, in a fixed order. The neighbour beyond the last cell is fixed
at `1`. The neighbour beyond the first cell is a random bit, which is `1` with probability `p`, independently from sweep
to sweep.

* `cutoff_right_wall_one`: for fixed `p` in `(0, 1)` with `p ≠ 1/2` and fixed `ε` in `(0, 1)`, the first time at which the
  distance to equilibrium is at most `ε` differs from `n log n / log (1 / |2p - 1|)` by at most a constant times `n`, for
  every `n ≥ 2` and every update order. The constant depends on `p` and `ε` only.

More generally the first cell may flip with probability `a` if it is `0` and `b` if it is `1`, whenever its right
neighbour is `0`, for rates `a, b ∈ [0, 1]`. Random bits are the case `a = b = p`. Put `κ = a + b - 1`.

* `update_orders_conjugate`, `coordinates_deterministic`, `coordinates_bijective`, `transition_formula`: Theorem 1. All
  update orders give the same chain up to one relabelling of the states, and the probabilities of all `t`-step
  transitions are explicit products.
* `random_bit_case`, `letter_chain`, `step_changes_class`, `equilibrium`, `equilibrium_equal_rates`, `distance_of_order`,
  `distance_example`: the case of random bits, the equilibrium law and the distance to it.
* `cutoff_two_rates`, `random_bit_profile`, `random_bit_limit_points`: Theorem 2. Cutoff for `a, b ∈ [0, 1)` with
  `(a, b) ≠ (0, 0)` and `a + b ≠ 1`, and for random bits with `p ∉ {0, 1/2, 1}` the uniform approximation of the distance
  and the absence of a single limiting profile.
* `sweep_diagonalizable`, `balanced_rates`: Theorem 3. For `a + b ≠ 1`, the transition matrix is diagonalizable over `ℂ`
  and each eigenvalue `μ` satisfies `μ^(2m) = κ^j` for some `j ∈ {0, …, m}`. For `a + b = 1`, the chain reaches equilibrium on
  the occupied parity class by `3n - 4` sweeps. If also `0 < a < 1`, this bound is sharp and the largest Jordan block at
  zero has size `3n - 4`.
* `absorbing_rate_bounds`, `cutoff_absorbing_rate`: Theorem 4. Cutoff at twice the time when one rate is `1` and the
  other one lies in `(0, 1)`.
* `rate_cases`: the four cases that cover all rates `a, b ∈ [0, 1]`.
* `comparison_inequalities`, `comparison_exponential`: the step in the proof of Theorem 2 that compares the distance
  `d_x(t)` of the row with the distance of the word process from its product law, for `a, b ∈ [0, 1]` with
  `(a, b) ∉ {(0, 0), (1, 1)}`. The word process is a Markov chain on the words of `m` bits.
* `random_bit_profile_every_start`: for random bits with `p ∉ {0, 1/2, 1}` the uniform approximation of the distance from
  every start, for every update order and every relabelling of it.
* `random_bit_orders`: for random bits with `0 < p < 1` the distance from the worst start is the same for all update orders.
  From one and the same start the distance can depend on the order.

The distance to equilibrium is the total variation distance to the equilibrium law on the parity class that the chain
occupies at the time in question. It is taken from the worst start unless a statement names a start. The theorems are stated here and their proofs are left open.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-! ## The cellular automaton and its sweeps -/

/-- A state of a row of `n` cells: one bit for each cell. Cell `i : Fin n` is the cell `x_(i+1)` of the text. -/
abbrev State (n : ℕ) := Fin n → Bool

/-- The left neighbour of cell `i`. For the first cell it is the bit `L` at the left end of the row. -/
def leftNbr {n : ℕ} (L : Bool) (x : State n) (i : Fin n) : Bool :=
  if i.val = 0 then L
  else x ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- The right neighbour of cell `i`. For the last cell it is the right wall, which is fixed at `1`. -/
def rightNbr {n : ℕ} (x : State n) (i : Fin n) : Bool :=
  if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else true

/-- The Rule 54 update of cell `i`: the cell flips if and only if at least one of its two neighbours is `1`. -/
def update {n : ℕ} (L : Bool) (x : State n) (i : Fin n) : State n :=
  Function.update x i (xor (x i) (leftNbr L x i || rightNbr x i))

/-- One sweep with left bit `L`: the cells are updated one after the other in the order `σ 0, σ 1, …`, each update
using the current bits. Every cell is updated exactly once. -/
def sweep {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : Bool) (x : State n) : State n :=
  (List.finRange n).foldl (fun y k => update L y (σ k)) x

/-! ## The chain driven by random bits -/

/-- The transition matrix of one sweep when the left bit is `1` with probability `p` and `0` with probability
`1 - p`. A power of this matrix describes several sweeps with independent left bits. -/
noncomputable def bitKernel {n : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (State n) (State n) ℝ := fun x y =>
  (if sweep σ true x = y then p else 0) + (if sweep σ false x = y then 1 - p else 0)

/-- The uniform law on the parity class occupied after `t` sweeps from the state `x`, for a row of `m + 1` cells.
As the right wall is `1`, the last cell flips in every sweep. So the class occupied after `t` sweeps consists of the
`2 ^ m` states whose last cell is that of `x`, flipped `t` times. -/
noncomputable def classLaw {m : ℕ} (x : State (m + 1)) (t : ℕ) (y : State (m + 1)) : ℝ :=
  if y (Fin.last m) = xor (x (Fin.last m)) (decide (t % 2 = 1)) then (1 / 2 : ℝ) ^ m else 0

/-- The distance `d_n(t)` for random bits with `0 ≤ p < 1` and `n = m + 1`. Take the largest total variation
distance over starts `x` between the law after `t` sweeps and the uniform law on the class occupied at that time. -/
noncomputable def worstDist {m : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin (m + 1))) (t : ℕ) : ℝ :=
  ⨆ x : State (m + 1), (1 / 2 : ℝ) * ∑ y, |(bitKernel p σ ^ t) x y - classLaw x t y|

/-! ## The chain with two rates at the left end -/

/-- The probability that the update of cell `i` flips it, in the state `x`. The first cell flips with certainty if its
right neighbour is `1`. If its right neighbour is `0`, it flips with probability `a` if it is `0` and with probability
`b` if it is `1`. Every other cell follows Rule 54: it flips if and only if at least one of its neighbours is `1`.
(The left bit `false` in `leftNbr` is not used, since it matters only for the first cell.) -/
noncomputable def flipRate {n : ℕ} (a b : ℝ) (x : State n) (i : Fin n) : ℝ :=
  if i.val = 0 then (if rightNbr x i then 1 else if x i then b else a)
  else if leftNbr false x i || rightNbr x i then 1 else 0

/-- The transition matrix of the update of cell `i` for the rates `a` and `b`: the cell flips with probability
`flipRate a b x i`, and otherwise the state does not change. -/
noncomputable def siteKernel {n : ℕ} (a b : ℝ) (i : Fin n) : Matrix (State n) (State n) ℝ := fun x y =>
  (if Function.update x i (!x i) = y then flipRate a b x i else 0) + (if x = y then 1 - flipRate a b x i else 0)

/-- The transition matrix `P` of one sweep in the order `σ 0, σ 1, …` for the rates `a` and `b`. In the product the
left factor acts first. -/
noncomputable def rateKernel {n : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (State n) (State n) ℝ :=
  ((List.finRange n).map fun k => siteKernel a b (σ k)).prod

/-- The base order `1, n, n - 1, …, 2` for `n = m + 1` cells. With cells numbered from `0` it is
`0, m, m - 1, …, 1`. -/
def baseOrder (m : ℕ) : Equiv.Perm (Fin (m + 1)) := Fin.revPerm.trans (finRotate (m + 1))

/-! ## The coordinates of a state -/

/-- The second cell is `0`: the right neighbour of the first cell is `0`. In a row of at least two cells this is the
condition `x_2 = 0`. -/
def SecondCellZero {m : ℕ} (x : State (m + 1)) : Prop := rightNbr x 0 = false

/-- The time `t` at which the sequence of states `X` has its second cell equal to `0` for the `i`-th time, where `i` is
counted from `0`. (If there are not so many such times, the value is `0`.) -/
noncomputable def visitTime {m : ℕ} (X : ℕ → State (m + 1)) (i : ℕ) : ℕ := Nat.nth (fun t => SecondCellZero (X t)) i

/-- The states visited from `x` at the times `0, 1, 2, …` by sweeps in the base order whose left bits are all `0`. -/
def zeroBitRun {m : ℕ} (x : State (m + 1)) (t : ℕ) : State (m + 1) := (sweep (baseOrder m) false)^[t] x

/-- The coordinate `ρ(x)`: the first time at which the second cell is `0`, read off along the run with left bits `0`.
For a row of at least two cells and rates in `[0, 1]`, `coordinates_deterministic` says that every infinite path in the base
order that starts at `x` and whose steps have positive probability gives the same value. -/
noncomputable def rho {m : ℕ} (x : State (m + 1)) : ℕ := visitTime (zeroBitRun x) 0

/-- The coordinate `w(x) = (w_0, …, w_(m-1))`: the values of the first cell at the first `m` times at which the second
cell is `0`, read off along the run with left bits `0`. For a row of at least two cells and rates in `[0, 1]`,
`coordinates_deterministic` says that every infinite path in the base order that starts at `x` and whose steps have
positive probability gives the same values. -/
noncomputable def word {m : ℕ} (x : State (m + 1)) (i : Fin m) : Bool := zeroBitRun x (visitTime (zeroBitRun x) i) 0

/-- The number `c(x) = ρ(x) + w_1 + w_2 + ⋯ + w_(m-1)`. The letter `w_0` is left out. -/
noncomputable def clock {m : ℕ} (x : State (m + 1)) : ℕ :=
  rho x + ∑ i : Fin m, if i.val = 0 then 0 else (word x i).toNat

/-- The `2 × 2` matrix `K` with rows `(a, 1 - a)` and `(1 - b, b)`. Rows and columns are indexed by the bits `0`
(`false`) and `1` (`true`). -/
def letterKernel (a b : ℝ) : Matrix Bool Bool ℝ := fun u w =>
  if u then (if w then b else 1 - b) else (if w then 1 - a else a)

/-- The index `(J + i) mod m`. -/
def cyclicIndex {m : ℕ} (J : ℕ) (i : Fin m) : Fin m := ⟨(J + i.val) % m, Nat.mod_lt _ i.pos⟩

/-! ## Equilibrium and distance

For rates in `[0, 1]`, the formulas for `ϖ`, `ν` and the distances represent the quantities of the paper only for
`(a, b) ≠ (1, 1)`. Lean functions are total. At `(1, 1)` the paper chooses no stationary law of `K` and assigns no
meaning to these formulas. -/

/-- The law `ϖ` on one bit, with `ϖ_0 = (1 - b) / (1 - κ)` and `ϖ_1 = (1 - a) / (1 - κ)`, where `κ = a + b - 1`. It is
used for `(a, b) ≠ (1, 1)`. -/
noncomputable def letterLaw (a b : ℝ) (w : Bool) : ℝ :=
  if w then (1 - a) / (1 - (a + b - 1)) else (1 - b) / (1 - (a + b - 1))

/-- The equilibrium weight `ν(y)`, the product of the numbers `ϖ_(w_i)` over the letters `w_i` of the word of `y`. -/
noncomputable def eqLaw {m : ℕ} (a b : ℝ) (y : State (m + 1)) : ℝ := ∏ i : Fin m, letterLaw a b (word y i)

/-- The bijection `h` of the states turns the sweep in the order `σ` into the sweep in the base order: for all rates
`a` and `b` in `[0, 1]`, the probability of a step from `x` to `y` in the order `σ` is that of a step from `h x` to `h y`
in the base order. One `h` serves all rates. -/
def IsRelabelling {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ∀ x y : State (m + 1),
    rateKernel a b σ x y = rateKernel a b (baseOrder m) (h x) (h y)

/-- The equilibrium on the class occupied after `t` sweeps from `x`, for an order with relabelling `h`: the weight of `y`
is `ν(h y)` if `c(h y)` and `c(h x) + t` have the same parity, and `0` otherwise. -/
noncomputable def arrivalLaw {m : ℕ} (a b : ℝ) (h : Equiv.Perm (State (m + 1))) (x : State (m + 1)) (t : ℕ)
    (y : State (m + 1)) : ℝ :=
  if clock (h y) % 2 = (clock (h x) + t) % 2 then eqLaw a b (h y) else 0

/-- The distance `d_x(t)` for the order `σ` with relabelling `h`: the total variation distance between the law after `t`
sweeps from `x` and the equilibrium on the class occupied at that time. -/
noncomputable def rateStartDist {m : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1)))
    (x : State (m + 1)) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y, |(rateKernel a b σ ^ t) x y - arrivalLaw a b h x t y|

/-- The distance `d_n(t)`, with `n = m + 1`: the largest of the distances `d_x(t)` over all starts `x`. -/
noncomputable def rateWorstDist {m : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1)))
    (t : ℕ) : ℝ :=
  ⨆ x : State (m + 1), rateStartDist a b σ h x t

/-! ## The word process -/

/-- One step of the word process for the rates `a` and `b`, on the words `u = (u_0, …, u_(m-1))` of `m ≥ 1` letters: the
first letter `u_0` is dropped, the other letters move one place to the left, and the new last letter is drawn from the row
`K(u_0, ·)` of the matrix `K`. The entry at `(u, w)` is the probability of the step from `u` to `w`. -/
def wordStep {m : ℕ} (a b : ℝ) : Matrix (Fin m → Bool) (Fin m → Bool) ℝ := fun u w =>
  ∏ i : Fin m, if h : i.val + 1 < m then (if w i = u ⟨i.val + 1, h⟩ then 1 else 0)
    else letterKernel a b (u ⟨0, i.pos⟩) (w i)

/-- The product law `ϖ^m` on the words: the weight of `w` is the product of the numbers `ϖ_(w_i)`. It is
used for `(a, b) ≠ (1, 1)`. -/
noncomputable def wordLaw {m : ℕ} (a b : ℝ) (w : Fin m → Bool) : ℝ := ∏ i, letterLaw a b (w i)

/-- The sum `w_1 + ⋯ + w_(m-1)` of the letters of `w` without `w_0`. -/
def tailSum {m : ℕ} (w : Fin m → Bool) : ℕ := ∑ i : Fin m, if i.val = 0 then 0 else (w i).toNat

/-- The distance `D(J)`: the total variation distance between the law of the word process after `J` steps from the word `u`
and the product law `ϖ^m`. -/
noncomputable def wordDistance {m : ℕ} (a b : ℝ) (J : ℕ) (u : Fin m → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ w, |(wordStep a b ^ J) u w - wordLaw a b w|

/-! ## The profile for random bits -/

/-- The error function `erf(s) = (2 / √π) ∫_0^s exp (-v ^ 2) dv`. -/
noncomputable def erf (s : ℝ) : ℝ := 2 / √Real.pi * ∫ v in (0 : ℝ)..s, Real.exp (-v ^ 2)

/-- The function `g(y) = q ^ (2 ⌊y⌋) (1 - (1 - q ^ 2) {y})`, where `{y}` is the fractional part of `y`. The exponent
`2 ⌊y⌋` is an integer and can be negative. -/
noncomputable def profile (q y : ℝ) : ℝ := q ^ (2 * ⌊y⌋) * (1 - (1 - q ^ 2) * Int.fract y)

/-- The number `H = ((1 - q ^ 2) / (2 ℓ)) exp (2 ℓ / (1 - q ^ 2) - 1)`, where `ℓ = log (1 / q)`. -/
noncomputable def oscillation (q : ℝ) : ℝ :=
  (1 - q ^ 2) / (2 * Real.log (1 / q)) * Real.exp (2 * Real.log (1 / q) / (1 - q ^ 2) - 1)

/-- The time `t_n(θ) = ⌊m log m / log (1 / q) + θ m⌋`, with `m = n - 1`. A negative value is replaced by `0`, which for
`0 < q < 1` and fixed `θ` happens for finitely many `m` only. -/
noncomputable def windowTime (q θ : ℝ) (m : ℕ) : ℕ := ⌊(m : ℝ) * Real.log m / Real.log (1 / q) + θ * m⌋₊

/-! ## Eigenvalues and Jordan blocks -/

/-- The transition matrix `P` for the rates `a` and `b`, with its entries read as complex numbers. -/
noncomputable def complexKernel {n : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (State n) (State n) ℂ :=
  (rateKernel a b σ).map fun r => (r : ℂ)

/-- The complex matrix `A` is diagonalizable: `A S = S D` for an invertible matrix `S` and a diagonal matrix `D`. -/
def IsDiagonalizable.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∃ (S : Matrix ι ι ℂ) (d : ι → ℂ), IsUnit S ∧ A * S = S * Matrix.diagonal d

/-- There is a Jordan chain of length `k` for the matrix `A` and the number `μ`: a vector `v` with
`(A - μ) ^ k v = 0` and `(A - μ) ^ (k - 1) v ≠ 0`. This is impossible for `k = 0`. -/
def HasJordanChain.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (μ : ℂ) (k : ℕ) : Prop :=
  ∃ v : ι → ℂ, Matrix.mulVec ((A - μ • (1 : Matrix ι ι ℂ)) ^ k) v = 0 ∧
    Matrix.mulVec ((A - μ • (1 : Matrix ι ι ℂ)) ^ (k - 1)) v ≠ 0

/-- The largest Jordan block of `A` at the number `μ` has size `k`: there is a Jordan chain of length `k` for `μ`, and
none is longer. -/
def LargestJordanBlock.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (μ : ℂ) (k : ℕ) : Prop :=
  IsGreatest {j : ℕ | HasJordanChain A μ j} k

/-! ## Cutoff for random bits -/

/-- **Cutoff for the Rule 54 row driven by random bits.** Let `0 < p < 1` and `p ≠ 1/2`. For every `ε` in `(0, 1)` there
is a constant `C`, depending only on `p` and `ε`, such that for every row of `n = m + 1 ≥ 2` cells and every update order
the first time `T` at which the distance `d_n(T)` is at most `ε` exists and satisfies
`|T - n log n / log (1 / |2p - 1|)| ≤ C n`. Time is counted in sweeps, the right wall is `1`, and the distance is the
largest total variation distance, over all starts, to the uniform law on the parity class occupied at that time. -/
theorem cutoff_right_wall_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      ∀ σ : Equiv.Perm (Fin (m + 1)), ∃ T : ℕ,
        IsLeast {t : ℕ | worstDist p σ t ≤ ε} T ∧
        |(T : ℝ) - ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) /
            Real.log (1 / |2 * p - 1|)| ≤ C * ((m + 1 : ℕ) : ℝ) := by
  sorry

/-! ## Theorem 1: exact transition probabilities -/

/-- **Theorem 1(i).** For every update order `σ` of `n = m + 1 ≥ 2` cells there is a bijection `h` of the states with
`P^σ(x, y) = P^(π*)(h x, h y)` for all states `x`, `y` and all rates `a`, `b` in `[0, 1]`, where `π*` is the base order.
The bijection does not depend on the rates. -/
theorem update_orders_conjugate (m : ℕ) (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ h : Equiv.Perm (State (m + 1)), IsRelabelling σ h := by
  sorry

/-- **Theorem 1(ii), first sentence.** Let `n = m + 1 ≥ 2` and `a, b ∈ [0, 1]`, and let `X` be any path of the chain in
the base order, so that every step of `X` has positive probability. Then the second cell is `0` at infinitely many times,
the first of these times is `ρ(X 0)`, and at the first `m` of them the first cell shows the letters of `w(X 0)`. So `ρ`
and `w` do not depend on the random choices. -/
theorem coordinates_deterministic (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (X : ℕ → State (m + 1)) (hX : ∀ t : ℕ, 0 < rateKernel a b (baseOrder m) (X t) (X (t + 1))) :
    {t : ℕ | SecondCellZero (X t)}.Infinite ∧ visitTime X 0 = rho (X 0) ∧
      ∀ i : Fin m, X (visitTime X i) 0 = word (X 0) i := by
  sorry

/-- **Theorem 1(ii), second and third sentence.** For `n = m + 1 ≥ 2` the map `x ↦ (w(x), ρ(x))` is a bijection from the
set of all states onto the set of pairs `(w, r)` with `w ∈ {0,1}^m` and `0 ≤ r ≤ 1 - w_(m-1) + w_0`. The number `c(x)`
satisfies `0 ≤ c(x) ≤ m = n - 1`, and both bounds are attained. (`c(x)` is a natural number, so the lower bound needs no
statement.) -/
theorem coordinates_bijective (m : ℕ) (hm : 1 ≤ m) :
    Set.BijOn (fun x : State (m + 1) => (word x, rho x)) Set.univ
      {q : (Fin m → Bool) × ℕ | q.2 + (q.1 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat ≤ 1 + (q.1 ⟨0, hm⟩).toNat} ∧
    (∀ x : State (m + 1), clock x ≤ m) ∧
    (∃ x : State (m + 1), clock x = 0) ∧ ∃ x : State (m + 1), clock x = m := by
  sorry

/-- **Theorem 1(iii).** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]`, `t ≥ 0`, and let `P` be the transition matrix in the base
order. If `J = (t - c(x) + c(y)) / 2` is a nonnegative integer, then `P^t(x, y)` is the product over `0 ≤ i < m` of the
entries of `K ^ ⌊(J + i) / m⌋` at `(w(x)_((J + i) mod m), w(y)_i)`. If there is no such `J`, then `P^t(x, y) = 0`. The
condition on `J` is written `t + c(y) = 2 J + c(x)`. -/
theorem transition_formula (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (t : ℕ) (x y : State (m + 1)) :
    (∀ J : ℕ, t + clock y = 2 * J + clock x →
      (rateKernel a b (baseOrder m) ^ t) x y =
        ∏ i : Fin m, (letterKernel a b ^ ((J + i.val) / m)) (word x (cyclicIndex J i)) (word y i)) ∧
    ((∀ J : ℕ, t + clock y ≠ 2 * J + clock x) → (rateKernel a b (baseOrder m) ^ t) x y = 0) := by
  sorry

/-! ## The random-bit case, equilibrium and distance -/

/-- **The random-bit case `a = b = p`.** Let `n = m + 1 ≥ 2`, `0 ≤ p ≤ 1`, and let `σ` be any order. The chain with rates
`p`, `p` is the chain driven by random bits, and the sweeps with left bit `0` and with left bit `1` are permutations of
the states. If `p < 1`, then for every relabelling `h` of `σ` the equilibrium on the class occupied after `t` sweeps is
the uniform law on the states whose last cell is that of the start, flipped `t` times, and the two definitions of the
distance `d_n(t)` agree. -/
theorem random_bit_case (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : Equiv.Perm (Fin (m + 1))) :
    rateKernel p p σ = bitKernel p σ ∧ Function.Bijective (sweep σ false) ∧ Function.Bijective (sweep σ true) ∧
    (p < 1 → ∀ h : Equiv.Perm (State (m + 1)), IsRelabelling σ h → ∀ t : ℕ,
      (∀ x y : State (m + 1), arrivalLaw p p h x t y = classLaw x t y) ∧
      rateWorstDist p p σ h t = worstDist p σ t) := by
  sorry

/-- **The matrix `K` and its stationary law.** For `a, b ∈ [0, 1]` the matrix `K` is stochastic, and its characteristic
polynomial is `(X - 1) (X - κ)` with `κ = a + b - 1`. If `(a, b) ≠ (1, 1)`, then `ϖ` is a probability law on the two bits
and `ϖ K = ϖ`. -/
theorem letter_chain (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (∀ u w : Bool, 0 ≤ letterKernel a b u w) ∧ (∀ u : Bool, ∑ w, letterKernel a b u w = 1) ∧
    (letterKernel a b).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (a + b - 1)) ∧
    (¬ (a = 1 ∧ b = 1) →
      (∀ w : Bool, 0 ≤ letterLaw a b w) ∧ ∑ w, letterLaw a b w = 1 ∧
      Matrix.vecMul (letterLaw a b) (letterKernel a b) = letterLaw a b) := by
  sorry

/-- **Every step changes the class.** Let `n = m + 1 ≥ 2` and `a, b ∈ [0, 1]`. If a step from `x` to `y` in the base order
does not have probability `0`, then `c(x)` and `c(y)` have different parity. -/
theorem step_changes_class (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (x y : State (m + 1)) (hxy : rateKernel a b (baseOrder m) x y ≠ 0) : clock y % 2 = (clock x + 1) % 2 := by
  sorry

/-- **Equilibrium.** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]` and `(a, b) ∉ {(0, 0), (1, 1)}`. Then `ν` is a probability law
on the set `E_0` of the states with `c` even and on the set `E_1` of the states with `c` odd, and `ν P = ν` for the base
order. -/
theorem equilibrium (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h00 : ¬ (a = 0 ∧ b = 0)) (h11 : ¬ (a = 1 ∧ b = 1)) :
    (∀ y : State (m + 1), 0 ≤ eqLaw a b y) ∧
    (∀ e : ℕ, e < 2 → ∑ y : State (m + 1), (if clock y % 2 = e then eqLaw a b y else 0) = 1) ∧
    Matrix.vecMul (fun y : State (m + 1) => eqLaw a b y) (rateKernel a b (baseOrder m)) = fun y => eqLaw a b y := by
  sorry

/-- **Equilibrium for equal rates.** If `n = m + 1 ≥ 2` and `a = b` with `0 ≤ a < 1`, then `ν(y) = 2^(-(n-1))` for every
state `y`. -/
theorem equilibrium_equal_rates (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (y : State (m + 1)) :
    eqLaw a a y = (1 / 2 : ℝ) ^ m := by
  sorry

/-- **The distances for two orders.** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]` and `(a, b) ≠ (1, 1)`. For every
order `σ`, every relabelling `h` of `σ` and every `t`, the distance `d_x(t)` in the order `σ` is the distance
`d_(h x)(t)` in the base order. So the maximum `d_n(t)` over all starts is the same for every order. -/
theorem distance_of_order (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h11 : ¬ (a = 1 ∧ b = 1)) (σ : Equiv.Perm (Fin (m + 1)))
    (h : Equiv.Perm (State (m + 1))) (hh : IsRelabelling σ h) (t : ℕ) :
    (∀ x : State (m + 1),
      rateStartDist a b σ h x t = rateStartDist a b (baseOrder m) (Equiv.refl (State (m + 1))) (h x) t) ∧
    rateWorstDist a b σ h t = rateWorstDist a b (baseOrder m) (Equiv.refl (State (m + 1))) t := by
  sorry

/-- **The start has to be relabelled too.** For two cells, rates `a = b = 1/2`, the start `00` and one sweep, the distance
is `0` in the order `(1, 2)` and `1/2` in the order `(2, 1)`, whichever relabellings are used. -/
theorem distance_example :
    (∀ h : Equiv.Perm (State (1 + 1)), IsRelabelling (m := 1) (Equiv.refl (Fin (1 + 1))) h →
      rateStartDist (1 / 2) (1 / 2) (Equiv.refl (Fin (1 + 1))) h (fun _ => false) 1 = 0) ∧
    (∀ h : Equiv.Perm (State (1 + 1)), IsRelabelling (m := 1) (Equiv.swap 0 1) h →
      rateStartDist (1 / 2) (1 / 2) (Equiv.swap 0 1) h (fun _ => false) 1 = 1 / 2) := by
  sorry

/-! ## Theorem 2: cutoff when both rates are below 1 -/

/-- **Theorem 2(i).** Let `a, b ∈ [0, 1)` with `(a, b) ≠ (0, 0)` and `a + b ≠ 1`, and let `κ = a + b - 1`. Then
`0 < |κ| < 1`. For every `ε` in `(0, 1)` there is a constant `C`, depending only on `a`, `b` and `ε`, such that for every
`n = m + 1 ≥ 2`, every update order `σ` and every relabelling `h` of `σ` the first time `T` with `d_n(T) ≤ ε` exists and
satisfies `|T - n log n / log (1 / |κ|)| ≤ C n`. -/
theorem cutoff_two_rates (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (h00 : ¬ (a = 0 ∧ b = 0))
    (hab : a + b ≠ 1) :
    (0 < |a + b - 1| ∧ |a + b - 1| < 1) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      ∀ (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))), IsRelabelling σ h → ∃ T : ℕ,
        IsLeast {t : ℕ | rateWorstDist a b σ h t ≤ ε} T ∧
        |(T : ℝ) - ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / Real.log (1 / |a + b - 1|)| ≤
          C * ((m + 1 : ℕ) : ℝ) := by
  sorry

/-- **Theorem 2(ii).** Let `0 < p < 1`, `p ≠ 1/2`, `q = |2p - 1|` and `m = n - 1`. As `n → ∞`, the supremum over all
`t ≥ 0` of `|d_n(t) - erf (√(m g(t / (2m) - 1/4) / 8))|` tends to `0`, uniformly over the update orders: for every
`δ > 0` there is `M` such that the difference is at most `δ` for all `m ≥ M` with `m ≥ 1`, all orders and all `t`. -/
theorem random_bit_profile (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → ∀ (σ : Equiv.Perm (Fin (m + 1))) (t : ℕ),
      |worstDist p σ t - erf (√((m : ℝ) * profile |2 * p - 1| ((t : ℝ) / (2 * m) - 1 / 4) / 8))| ≤ δ := by
  sorry

/-- **Theorem 2(iii).** Let `0 < p < 1`, `p ≠ 1/2`, `q = |2p - 1|` and `m = n - 1`, let `θ` be a real number, and choose
any update order for each length. The set of limit points of the sequence `d_n(t_n(θ))`, `n → ∞`, is exactly the interval
from `erf (√(q^(θ - 1/2) / 8))` to `erf (√(H q^(θ - 1/2) / 8))`, and `H > 1`. A limit point is a number each of whose
neighbourhoods contains infinitely many terms of the sequence. -/
theorem random_bit_limit_points (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) (θ : ℝ)
    (σ : (m : ℕ) → Equiv.Perm (Fin (m + 1))) :
    {L : ℝ | MapClusterPt L atTop fun m : ℕ => worstDist p (σ m) (windowTime |2 * p - 1| θ m)} =
      Set.Icc (erf (√(|2 * p - 1| ^ (θ - 1 / 2) / 8)))
        (erf (√(oscillation |2 * p - 1| * |2 * p - 1| ^ (θ - 1 / 2) / 8))) ∧
    1 < oscillation |2 * p - 1| := by
  sorry

/-! ## Theorem 3: Jordan structure -/

/-- **Theorem 3(i).** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]`, `a + b ≠ 1` and `κ = a + b - 1`. For every update order the
matrix `P` is diagonalizable over the complex numbers, and every eigenvalue `μ` satisfies `μ^(2(n-1)) = κ^j` for some
`j ∈ {0, …, n - 1}`. If moreover `0 < |κ| < 1`, then the largest modulus below `1` of an eigenvalue is
`|κ|^(1 / (2(n-1)))`. -/
theorem sweep_diagonalizable (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a + b ≠ 1) (σ : Equiv.Perm (Fin (m + 1))) :
    IsDiagonalizable (complexKernel a b σ) ∧
    (∀ μ ∈ spectrum ℂ (complexKernel a b σ), ∃ j : ℕ, j ≤ m ∧ μ ^ (2 * m) = ((a + b - 1 : ℝ) : ℂ) ^ j) ∧
    (0 < |a + b - 1| → |a + b - 1| < 1 →
      IsGreatest {r : ℝ | r < 1 ∧ ∃ μ ∈ spectrum ℂ (complexKernel a b σ), ‖μ‖ = r}
        (|a + b - 1| ^ (1 / (2 * (m : ℝ))))) := by
  sorry

/-- **Theorem 3(ii).** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]` and `a + b = 1`, and let `h` be a relabelling of the update
order `σ`. Then `d_n(t) = 0` for all `t ≥ 3n - 4`. If moreover `0 < a < 1`, then `d_n(3n - 5) > 0`, the only nonzero
eigenvalues of `P` are `1` and `-1`, both are simple roots of the characteristic polynomial, and the largest Jordan block
of `P` at the eigenvalue `0` has size `3n - 4`. -/
theorem balanced_rates (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a + b = 1) (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))) (hh : IsRelabelling σ h) :
    (∀ t : ℕ, 3 * (m + 1) - 4 ≤ t → rateWorstDist a b σ h t = 0) ∧
    (0 < a → a < 1 →
      0 < rateWorstDist a b σ h (3 * (m + 1) - 5) ∧
      (∀ μ ∈ spectrum ℂ (complexKernel a b σ), μ ≠ 0 → μ = 1 ∨ μ = -1) ∧
      (complexKernel a b σ).charpoly.rootMultiplicity 1 = 1 ∧
      (complexKernel a b σ).charpoly.rootMultiplicity (-1) = 1 ∧
      LargestJordanBlock (complexKernel a b σ) 0 (3 * (m + 1) - 4)) := by
  sorry

/-! ## Theorem 4: cutoff when one rate is 1 -/

/-- **Theorem 4, exact bounds.** Let one of the rates `a`, `b` be `1` and the other one be `κ` with `0 < κ < 1`, and let
`n = m + 1 ≥ 2`. Then `a + b - 1 = κ`, and `ν` gives mass `1` to a single state in each of the classes `E_0`, `E_1`. For
every update order, every relabelling of it and every `t ≥ 0`,
`1 - exp (-m κ^(t / (2m) + 3/2)) ≤ d_n(t) ≤ m κ^(t / (2m) - 3/2)`. -/
theorem absorbing_rate_bounds (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (a b : ℝ) (hab : (a = 1 ∧ b = κ) ∨ (a = κ ∧ b = 1))
    (m : ℕ) (hm : 1 ≤ m) :
    a + b - 1 = κ ∧
    (∀ e : ℕ, e < 2 → ∃ y : State (m + 1), clock y % 2 = e ∧ eqLaw a b y = 1 ∧
      ∀ z : State (m + 1), clock z % 2 = e → z ≠ y → eqLaw a b z = 0) ∧
    ∀ (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))), IsRelabelling σ h → ∀ t : ℕ,
      1 - Real.exp (-((m : ℝ) * κ ^ ((t : ℝ) / (2 * m) + 3 / 2))) ≤ rateWorstDist a b σ h t ∧
      rateWorstDist a b σ h t ≤ (m : ℝ) * κ ^ ((t : ℝ) / (2 * m) - 3 / 2) := by
  sorry

/-- **Theorem 4, cutoff at twice the time.** Let `0 < κ < 1` and `0 < ε < 1`. There is a constant `C`, depending only on
`κ` and `ε`, such that the following holds if one of the rates `a`, `b` is `1` and the other one is `κ`. For every
`n = m + 1 ≥ 2`, every update order `σ` and every relabelling `h` of `σ` the first time `T` with `d_n(T) ≤ ε` exists and
satisfies `|T - 2 n log n / log (1 / κ)| ≤ C n`. -/
theorem cutoff_absorbing_rate (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ a b : ℝ, (a = 1 ∧ b = κ) ∨ (a = κ ∧ b = 1) → ∀ m : ℕ, 1 ≤ m →
      ∀ (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))), IsRelabelling σ h → ∃ T : ℕ,
        IsLeast {t : ℕ | rateWorstDist a b σ h t ≤ ε} T ∧
        |(T : ℝ) - 2 * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) / Real.log (1 / κ)| ≤
          C * ((m + 1 : ℕ) : ℝ) := by
  sorry

/-! ## All rates -/

/-- **All rates.** Every pair `(a, b)` with `a, b ∈ [0, 1]` falls in exactly one of four cases: both rates are `0` or both
are `1`; `a + b = 1`; both rates are below `1`, not both are `0`, and `a + b ≠ 1`; exactly one rate is `1` and the other
one lies in `(0, 1)`. In the first case `P` is a permutation matrix for every number `n = m + 1 ≥ 2` of cells and every
update order. The other cases are those of `balanced_rates`, `cutoff_two_rates`, and `absorbing_rate_bounds` with
`cutoff_absorbing_rate`. -/
theorem rate_cases (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (∃! i : Fin 4, (![(a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1), a + b = 1,
      a < 1 ∧ b < 1 ∧ ¬ (a = 0 ∧ b = 0) ∧ a + b ≠ 1,
      (a = 1 ∧ 0 < b ∧ b < 1) ∨ (b = 1 ∧ 0 < a ∧ a < 1)] : Fin 4 → Prop) i) ∧
    ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) → ∀ m : ℕ, 1 ≤ m → ∀ σ : Equiv.Perm (Fin (m + 1)),
      ∃ τ : Equiv.Perm (State (m + 1)), ∀ x y : State (m + 1), rateKernel a b σ x y = if τ x = y then 1 else 0) := by
  sorry

/-! ## The comparison step in the proof of Theorem 2 -/

/-- **The two comparison inequalities (Proposition 3).** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]` and
`(a, b) ∉ {(0, 0), (1, 1)}`. Let `x` be a state, `t ≥ 0` a time in the base order and `J ≥ 0` a number of steps of the word
process, and let `D_x(J)` be the distance of the word process from the product law `ϖ^m` after `J` steps from the word
`w(x)`. Then `d_x(t)` is at most `D_x(J)` plus the weight under `ν` of the states `y` in the class occupied at time `t` with
`(t - c(x) + c(y)) / 2 < J`, and `D_x(J)` is at most `d_x(t)` plus the weight under `ϖ^m` of the words `W` with
`2 J + c(x) - (W_1 + ⋯ + W_(m-1)) < t`. -/
theorem comparison_inequalities (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h00 : ¬ (a = 0 ∧ b = 0)) (h11 : ¬ (a = 1 ∧ b = 1)) (x : State (m + 1)) (t J : ℕ) :
    rateStartDist a b (baseOrder m) (Equiv.refl (State (m + 1))) x t ≤ wordDistance a b J (word x) +
      ∑ y : State (m + 1),
        (if clock y % 2 = (clock x + t) % 2 ∧ t + clock y < 2 * J + clock x then eqLaw a b y else 0) ∧
    wordDistance a b J (word x) ≤ rateStartDist a b (baseOrder m) (Equiv.refl (State (m + 1))) x t +
      ∑ W : Fin m → Bool, (if 2 * J + clock x < t + tailSum W then wordLaw a b W else 0) := by
  sorry

/-- **The comparison with exponential errors (Corollary 4).** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]` and
`(a, b) ∉ {(0, 0), (1, 1)}`, let `x`, `t`, `J` and `D_x(J)` be as in `comparison_inequalities`, and put
`J* = (t - c(x) + ϖ_1 m) / 2`. For every real `h ≥ 1`: if `J ≤ J* - h`, then `d_x(t) ≤ D_x(J) + 2 exp (-2 h^2 / m)`, and if
`J ≥ J* + h`, then `d_x(t) ≥ D_x(J) - exp (-2 h^2 / m)`. -/
theorem comparison_exponential (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h00 : ¬ (a = 0 ∧ b = 0)) (h11 : ¬ (a = 1 ∧ b = 1)) (x : State (m + 1)) (t J : ℕ) (h : ℝ) (hh : 1 ≤ h) :
    ((J : ℝ) ≤ ((t : ℝ) - clock x + letterLaw a b true * m) / 2 - h →
      rateStartDist a b (baseOrder m) (Equiv.refl (State (m + 1))) x t ≤
        wordDistance a b J (word x) + 2 * Real.exp (-(2 * h ^ 2 / m))) ∧
    (((t : ℝ) - clock x + letterLaw a b true * m) / 2 + h ≤ J →
      wordDistance a b J (word x) - Real.exp (-(2 * h ^ 2 / m)) ≤
        rateStartDist a b (baseOrder m) (Equiv.refl (State (m + 1))) x t) := by
  sorry

/-! ## The profile from every start -/

/-- **The profile from every start.** Let `0 < p < 1`, `p ≠ 1/2`, `q = |2p - 1|` and `m = n - 1`. As `n → ∞`, the
distance `d_x(t)` from the start `x` is close to `erf (√(m g((t - c(h(x))) / (2m) + 1/4) / 8))`, uniformly over all update
orders `σ`, all relabellings `h` of them, all starts `x` and all `t ≥ 0`: for every `δ > 0` there is `M` such that the
difference is at most `δ` for all `m ≥ M` with `m ≥ 1` and all such `σ`, `h`, `x` and `t`. In the base order `h` may be the
identity. -/
theorem random_bit_profile_every_start (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      ∀ (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))), IsRelabelling σ h →
        ∀ (x : State (m + 1)) (t : ℕ),
          |rateStartDist p p σ h x t -
            erf (√((m : ℝ) * profile |2 * p - 1| (((t : ℝ) - clock (h x)) / (2 * m) + 1 / 4) / 8))| ≤ δ := by
  sorry

/-! ## Random bits: the worst start and a fixed start -/

/-- **The update order for random bits.** Let `0 < p < 1`. For every `n = m + 1 ≥ 2` and every `t ≥ 0` the distance
`d_n(t)` from the worst start is the same for all update orders. From a fixed start the distance can depend on the order:
for two cells, the start `00` and one sweep it is `|p - 1/2|` in the order `(1, 2)` and `1/2` in the order `(2, 1)`, and
`|p - 1/2| < 1/2`. -/
theorem random_bit_orders (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ m : ℕ, 1 ≤ m → ∀ (σ τ : Equiv.Perm (Fin (m + 1))) (t : ℕ), worstDist p σ t = worstDist p τ t) ∧
    (1 / 2 : ℝ) * ∑ y : State (1 + 1), |(bitKernel p (Equiv.refl (Fin (1 + 1))) ^ 1) (fun _ => false) y -
      classLaw (m := 1) (fun _ => false) 1 y| = |p - 1 / 2| ∧
    (1 / 2 : ℝ) * ∑ y : State (1 + 1), |(bitKernel p (Equiv.swap (0 : Fin (1 + 1)) 1) ^ 1) (fun _ => false) y -
      classLaw (m := 1) (fun _ => false) 1 y| = 1 / 2 ∧
    |p - 1 / 2| < 1 / 2 := by
  sorry

end CutoffRuleCellularAutomatonDriven
