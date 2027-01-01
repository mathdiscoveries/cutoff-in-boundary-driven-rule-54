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
# Definitions

The Rule 54 row of cells with right wall `1`, its sweeps, the transition matrices for random bits and for two rates at the
left end, the coordinates `ρ`, `w` and `c` of a state, the equilibrium law, the distances to it, the word
process with its product law, and the functions in the profile. The same definitions stand in `Challenge.lean`.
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

end CutoffRuleCellularAutomatonDriven
