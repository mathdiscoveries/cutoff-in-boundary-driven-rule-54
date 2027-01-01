/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.RandomBits
public import CutoffRuleCellularAutomatonDriven.Cutoff
public import CutoffRuleCellularAutomatonDriven.LimitPoints
public import CutoffRuleCellularAutomatonDriven.Spectrum
public import CutoffRuleCellularAutomatonDriven.Balanced
public import CutoffRuleCellularAutomatonDriven.Absorbing
public import CutoffRuleCellularAutomatonDriven.SmallCases
public import CutoffRuleCellularAutomatonDriven.Concentration

/-!
# The compared theorems

This file proves the statements of `Challenge.lean`, under the same names. A row has `n = m + 1` cells, numbered from `0`,
and the right wall is `1`.
-/

@[expose] public section

set_option linter.unusedVariables false

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-! ## Auxiliary facts for the statements below -/

theorem two_cells_start (σ : Equiv.Perm (Fin (1 + 1))) (h : Equiv.Perm (State (1 + 1)))
    (hh : IsRelabelling (m := 1) σ h) : rateStartDist (1 / 2) (1 / 2) σ h (fun _ => false) 1 =
      1 / 2 * ∑ y, |bitKernel (1 / 2) σ (fun _ => false) y - if y 1 = true then 1 / 2 else 0| := by
  unfold rateStartDist
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [arrivalLaw_eq_classLaw le_rfl (by norm_num) hh, rateKernel_random, pow_one]
  congr 2
  unfold classLaw
  rw [pow_one]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  change y 1 = xor false (decide (1 % 2 = 1)) ↔ _
  simp

/-- Exactly one of four statements holds if one of them holds and no two hold together. -/
theorem existsUnique_four (P : Fin 4 → Prop) (h : ∃ i, P i) (h' : ∀ i j, P i → P j → i = j) : ∃! i, P i := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi, fun j hj => h' j i hj hi⟩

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
  intro ε hε hε1
  have hκ : p + p - 1 ≠ 0 := fun h => hp (by linarith)
  have e : p + p - 1 = 2 * p - 1 := by ring
  have hκ1 : |p + p - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := baseDist_window hp0.le hp1 hp0.le hp1 hκ hκ1 hε hε1
  refine ⟨C, fun m hm σ => ?_⟩
  simp only [worstDist_eq_baseDist hm hp0.le hp1 σ]
  rw [← e]
  exact hC m hm

/-! ## Theorem 1: exact transition probabilities -/

/-- **Theorem 1(i).** For every update order `σ` of `n = m + 1 ≥ 2` cells there is a bijection `h` of the states with
`P^σ(x, y) = P^(π*)(h x, h y)` for all states `x`, `y` and all rates `a`, `b` in `[0, 1]`, where `π*` is the base order.
The bijection does not depend on the rates. -/
theorem update_orders_conjugate (m : ℕ) (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ h : Equiv.Perm (State (m + 1)), IsRelabelling σ h := by
  exact exists_relabelling σ

/-- **Theorem 1(ii), first sentence.** Let `n = m + 1 ≥ 2` and `a, b ∈ [0, 1]`, and let `X` be any path of the chain in
the base order, so that every step of `X` has positive probability. Then the second cell is `0` at infinitely many times,
the first of these times is `ρ(X 0)`, and at the first `m` of them the first cell shows the letters of `w(X 0)`. So `ρ`
and `w` do not depend on the random choices. -/
theorem coordinates_deterministic (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (X : ℕ → State (m + 1)) (hX : ∀ t : ℕ, 0 < rateKernel a b (baseOrder m) (X t) (X (t + 1))) :
    {t : ℕ | SecondCellZero (X t)}.Infinite ∧ visitTime X 0 = rho (X 0) ∧
      ∀ i : Fin m, X (visitTime X i) 0 = word (X 0) i := by
  have hp : IsPath X := fun t => exists_sweep_of_pos (hX t).ne'
  obtain ⟨h1, h2⟩ := coordinates_of_path hm hp
  have hv := fun i => visitTime_eq_iterate hm hp i
  have h0 : visitTime X 0 = rho (X 0) := (hv 0).trans h1
  have hr := hp.isRun hm
  have hvisit : ∀ i, SecondCellZero (X (visitTime X i)) := fun i => by
    rw [hv i, secondCellZero_iff]
    exact hr.visit_iterate hm hr.visit_firstVisit i
  have hmono : StrictMono (visitTime X) := strictMono_nat_of_lt_succ fun i => by
    rw [hv, hv, Function.iterate_succ_apply']
    exact lt_nxt _ _
  refine ⟨Set.infinite_of_injective_forall_mem hmono.injective hvisit, h0, fun i => ?_⟩
  rw [word_eq_letter hm, ← h2 i.val i.isLt, ← h1, ← hv, cell_zero]

/-- **Theorem 1(ii), second and third sentence.** For `n = m + 1 ≥ 2` the map `x ↦ (w(x), ρ(x))` is a bijection from the
set of all states onto the set of pairs `(w, r)` with `w ∈ {0,1}^m` and `0 ≤ r ≤ 1 - w_(m-1) + w_0`. The number `c(x)`
satisfies `0 ≤ c(x) ≤ m = n - 1`, and both bounds are attained. (`c(x)` is a natural number, so the lower bound needs no
statement.) -/
theorem coordinates_bijective (m : ℕ) (hm : 1 ≤ m) :
    Set.BijOn (fun x : State (m + 1) => (word x, rho x)) Set.univ
      {q : (Fin m → Bool) × ℕ | q.2 + (q.1 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat ≤ 1 + (q.1 ⟨0, hm⟩).toNat} ∧
    (∀ x : State (m + 1), clock x ≤ m) ∧
    (∃ x : State (m + 1), clock x = 0) ∧ ∃ x : State (m + 1), clock x = m := by
  refine ⟨⟨fun x _ => ?_, (pair_injective hm).injOn, fun q hq => ?_⟩, clock_le hm, ?_, ?_⟩
  · exact (mem_admissible hm _).1 (pair_mem hm x)
  · obtain ⟨x, hx⟩ := exists_state hm q ((mem_admissible hm q).2 hq)
    exact ⟨x, Set.mem_univ x, hx⟩
  · obtain ⟨x, -, hx⟩ := exists_clock_zero hm
    exact ⟨x, hx⟩
  · obtain ⟨x, -, hx⟩ := exists_clock_max hm
    exact ⟨x, hx⟩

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
  exact kernel_pow hm a b t x y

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
  exact ⟨rateKernel_random p σ, sweep_bijective σ false, sweep_bijective σ true, fun hp h hh t =>
    ⟨fun x y => arrivalLaw_eq_classLaw hm hp.ne hh x t y, rateWorstDist_eq_worstDist hm hp.ne hh t⟩⟩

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
  refine ⟨letterKernel_nonneg ha ha1 hb hb1, letterKernel_sum a b, letterKernel_charpoly a b, fun h => ?_⟩
  have hκ := kappa_ne_one ha1 hb1 h
  exact ⟨letterLaw_nonneg ha1 hb1, by rw [Fintype.sum_bool]; exact letterLaw_sum hκ, letterLaw_vecMul hκ⟩

/-- **Every step changes the class.** Let `n = m + 1 ≥ 2` and `a, b ∈ [0, 1]`. If a step from `x` to `y` in the base order
does not have probability `0`, then `c(x)` and `c(y)` have different parity. -/
theorem step_changes_class (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (x y : State (m + 1)) (hxy : rateKernel a b (baseOrder m) x y ≠ 0) : clock y % 2 = (clock x + 1) % 2 := by
  exact kernel_pow_parity hm (t := 1) (by rwa [pow_one])

/-- **Equilibrium.** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]` and `(a, b) ∉ {(0, 0), (1, 1)}`. Then `ν` is a probability law
on the set `E_0` of the states with `c` even and on the set `E_1` of the states with `c` odd, and `ν P = ν` for the base
order. -/
theorem equilibrium (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h00 : ¬ (a = 0 ∧ b = 0)) (h11 : ¬ (a = 1 ∧ b = 1)) :
    (∀ y : State (m + 1), 0 ≤ eqLaw a b y) ∧
    (∀ e : ℕ, e < 2 → ∑ y : State (m + 1), (if clock y % 2 = e then eqLaw a b y else 0) = 1) ∧
    Matrix.vecMul (fun y : State (m + 1) => eqLaw a b y) (rateKernel a b (baseOrder m)) = fun y => eqLaw a b y := by
  have hκ := abs_kappa_lt_one ha ha1 hb hb1 h00 h11
  refine ⟨eqLaw_nonneg ha1 hb1, fun e he => ?_, eqLaw_vecMul hm hκ⟩
  have h := sum_classWeight hm hκ e
  unfold classWeight at h
  rwa [Nat.mod_eq_of_lt he] at h

/-- **Equilibrium for equal rates.** If `n = m + 1 ≥ 2` and `a = b` with `0 ≤ a < 1`, then `ν(y) = 2^(-(n-1))` for every
state `y`. -/
theorem equilibrium_equal_rates (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (y : State (m + 1)) :
    eqLaw a a y = (1 / 2 : ℝ) ^ m := by
  exact eqLaw_equal ha1.ne y

/-- **The distances for two orders.** Let `n = m + 1 ≥ 2`, `a, b ∈ [0, 1]` and `(a, b) ≠ (1, 1)`. For every
order `σ`, every relabelling `h` of `σ` and every `t`, the distance `d_x(t)` in the order `σ` is the distance
`d_(h x)(t)` in the base order. So the maximum `d_n(t)` over all starts is the same for every order. -/
theorem distance_of_order (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h11 : ¬ (a = 1 ∧ b = 1)) (σ : Equiv.Perm (Fin (m + 1)))
    (h : Equiv.Perm (State (m + 1))) (hh : IsRelabelling σ h) (t : ℕ) :
    (∀ x : State (m + 1),
      rateStartDist a b σ h x t = rateStartDist a b (baseOrder m) (Equiv.refl (State (m + 1))) (h x) t) ∧
    rateWorstDist a b σ h t = rateWorstDist a b (baseOrder m) (Equiv.refl (State (m + 1))) t := by
  exact ⟨fun x => rateStartDist_relabel ha ha1 hb hb1 hh t x, rateWorstDist_relabel ha ha1 hb hb1 hh t⟩

/-- **The start has to be relabelled too.** For two cells, rates `a = b = 1/2`, the start `00` and one sweep, the distance
is `0` in the order `(1, 2)` and `1/2` in the order `(2, 1)`, whichever relabellings are used. -/
theorem distance_example :
    (∀ h : Equiv.Perm (State (1 + 1)), IsRelabelling (m := 1) (Equiv.refl (Fin (1 + 1))) h →
      rateStartDist (1 / 2) (1 / 2) (Equiv.refl (Fin (1 + 1))) h (fun _ => false) 1 = 0) ∧
    (∀ h : Equiv.Perm (State (1 + 1)), IsRelabelling (m := 1) (Equiv.swap 0 1) h →
      rateStartDist (1 / 2) (1 / 2) (Equiv.swap 0 1) h (fun _ => false) 1 = 1 / 2) := by
  have s1 : sweep (Equiv.refl (Fin (1 + 1))) true (fun _ => false) = ![true, true] := by decide
  have s2 : sweep (Equiv.refl (Fin (1 + 1))) false (fun _ => false) = ![false, true] := by decide
  have s3 : sweep (Equiv.swap (0 : Fin (1 + 1)) 1) true (fun _ => false) = ![true, true] := by decide
  have s4 : sweep (Equiv.swap (0 : Fin (1 + 1)) 1) false (fun _ => false) = ![true, true] := by decide
  constructor
  · intro h hh
    rw [two_cells_start _ h hh, sum_state_two]
    unfold bitKernel
    rw [s1, s2]
    norm_num
  · intro h hh
    rw [two_cells_start _ h hh, sum_state_two]
    unfold bitKernel
    rw [s3, s4]
    norm_num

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
  have hκ : a + b - 1 ≠ 0 := fun h => hab (by linarith)
  have hκ1 : |a + b - 1| < 1 := abs_kappa_lt_one ha ha1.le hb hb1.le h00 fun h => ha1.ne h.1
  refine ⟨⟨abs_pos.2 hκ, hκ1⟩, fun ε hε hε1 => ?_⟩
  obtain ⟨C, hC⟩ := baseDist_window ha ha1 hb hb1 hκ hκ1 hε hε1
  refine ⟨C, fun m hm σ h hh => ?_⟩
  simp only [rateWorstDist_relabel ha ha1.le hb hb1.le hh]
  exact hC m hm

/-- **Theorem 2(ii).** Let `0 < p < 1`, `p ≠ 1/2`, `q = |2p - 1|` and `m = n - 1`. As `n → ∞`, the supremum over all
`t ≥ 0` of `|d_n(t) - erf (√(m g(t / (2m) - 1/4) / 8))|` tends to `0`, uniformly over the update orders: for every
`δ > 0` there is `M` such that the difference is at most `δ` for all `m ≥ M` with `m ≥ 1`, all orders and all `t`. -/
theorem random_bit_profile (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → ∀ (σ : Equiv.Perm (Fin (m + 1))) (t : ℕ),
      |worstDist p σ t - erf (√((m : ℝ) * profile |2 * p - 1| ((t : ℝ) / (2 * m) - 1 / 4) / 8))| ≤ δ := by
  intro δ hδ
  obtain ⟨M, hM⟩ := baseDist_profile hp0 hp1 hp hδ
  refine ⟨M, fun m hmM hm σ t => ?_⟩
  rw [worstDist_eq_baseDist hm hp0.le hp1 σ]
  exact hM m hmM hm t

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
  obtain ⟨hq, hq1⟩ := q_bounds hp0 hp1 hp
  refine ⟨?_, one_lt_oscillation hq hq1⟩
  refine Eq.trans ?_ (baseDist_limit_points hp0 hp1 hp θ)
  ext L
  have h : (fun m : ℕ => worstDist p (σ m) (windowTime |2 * p - 1| θ m)) =ᶠ[atTop]
      fun m : ℕ => baseDist m p p (windowTime |2 * p - 1| θ m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact worstDist_eq_baseDist hm hp0.le hp1 (σ m) _
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, MapClusterPt, MapClusterPt, Filter.map_congr h]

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
  exact diagonalizable_all_orders ha ha1 hb hb1 hab hm σ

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
  have e1 : 3 * (m + 1) - 4 = 3 * m - 1 := by omega
  have e2 : 3 * (m + 1) - 5 = 3 * m - 2 := by omega
  have hd := fun t => rateWorstDist_relabel ha ha1 hb hb1 hh t
  rw [e1, e2]
  refine ⟨fun t ht => (hd t).trans (baseDist_balanced hm hab ht), fun h0 h1 => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hd]
    exact baseDist_late hm hab h0 h1
  · exact fun μ hμ h => eigenvalue_balanced hm ha ha1 hb hb1 hab σ hμ h
  · exact simple_root hm ha ha1 hb hb1 hab (by norm_num) σ
  · exact simple_root hm ha ha1 hb hb1 hab (by norm_num) σ
  · exact largest_block hm ha ha1 hb hb1 hab h0 h1 σ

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
  obtain ⟨ha, ha1, hb, hb1, -⟩ := absorbing_range hκ0 hκ1 hab
  obtain ⟨hs, u, hu⟩ := exists_absorbing hκ1 hab
  refine ⟨hs, fun e he => ?_, fun σ h hh t => ?_⟩
  · obtain ⟨y, hy, hc⟩ := exists_absorbing_state hm u e
    rw [Nat.mod_eq_of_lt he] at hc
    refine ⟨y, hc, by rw [eqLaw_absorbing hu, ite_eq_left hy], fun z hz hne => ?_⟩
    rw [eqLaw_absorbing hu, ite_eq_right]
    exact fun h => hne (absorbing_unique hm h hy (hz.trans hc.symm))
  · rw [rateWorstDist_relabel ha ha1 hb hb1 hh]
    exact ⟨le_baseDist_absorbing hκ0 hκ1 hab hm t, baseDist_absorbing_le hκ0 hκ1 hab hm t⟩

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
  obtain ⟨C₁, hC₁⟩ := baseDist_absorbing_window hκ0 hκ1 (Or.inl ⟨rfl, rfl⟩) hε0 hε1
  obtain ⟨C₂, hC₂⟩ := baseDist_absorbing_window hκ0 hκ1 (Or.inr ⟨rfl, rfl⟩) hε0 hε1
  refine ⟨max C₁ C₂, fun a b hab m hm σ h hh => ?_⟩
  obtain ⟨ha, ha1, hb, hb1, -⟩ := absorbing_range hκ0 hκ1 hab
  simp only [rateWorstDist_relabel ha ha1 hb hb1 hh]
  have hn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨T, h1, h2⟩ := hC₁ m hm
    exact ⟨T, h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)⟩
  · obtain ⟨T, h1, h2⟩ := hC₂ m hm
    exact ⟨T, h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)⟩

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
  constructor
  · refine existsUnique_four _ ?_ ?_
    · by_cases h1 : a + b = 1
      · exact ⟨1, h1⟩
      rcases ha1.lt_or_eq with ha2 | ha2 <;> rcases hb1.lt_or_eq with hb2 | hb2
      · by_cases h0 : a = 0 ∧ b = 0
        · exact ⟨0, Or.inl h0⟩
        · exact ⟨2, ha2, hb2, h0, h1⟩
      · refine ⟨3, Or.inr ⟨hb2, ha.lt_of_ne fun h => h1 ?_, ha2⟩⟩
        rw [← h, hb2, zero_add]
      · refine ⟨3, Or.inl ⟨ha2, hb.lt_of_ne fun h => h1 ?_, hb2⟩⟩
        rw [← h, ha2, add_zero]
      · exact ⟨0, Or.inr ⟨ha2, hb2⟩⟩
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hi hj
           grind)
  · intro h m _ σ
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Equiv.ofBijective _ (sweep_bijective σ false), fun x y => ?_⟩
      rw [rateKernel_random, bitKernel]
      simp
    · refine ⟨Equiv.ofBijective _ (sweep_bijective σ true), fun x y => ?_⟩
      rw [rateKernel_random, bitKernel]
      simp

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
  have hκ := abs_kappa_lt_one ha ha1 hb hb1 h00 h11
  have hne : a + b - 1 ≠ 1 := fun hc => by rw [hc, abs_one] at hκ; exact lt_irrefl _ hκ
  rw [wordDistance_eq hne, ← earlyWeight_eq]
  exact ⟨startDist_le_wordDist hm ha ha1 hb hb1 hκ x t J, wordDist_le_startDist hm ha ha1 hb hb1 hκ x t J⟩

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
  have hκ := abs_kappa_lt_one ha ha1 hb hb1 h00 h11
  have hne : a + b - 1 ≠ 1 := fun hc => by rw [hc, abs_one] at hκ; exact lt_irrefl _ hκ
  rw [wordDistance_eq hne]
  refine ⟨fun hJ => ?_, fun hJ => ?_⟩
  · exact (startDist_le_wordDist hm ha ha1 hb hb1 hκ x t J).trans
      (add_le_add le_rfl (earlyWeight_le ha1 hb1 hne hm x t J hh hJ))
  · have h1 := wordDist_le_startDist hm ha ha1 hb hb1 hκ x t J
    have h2 := lateWeight_le ha1 hb1 hne hm x t J hh hJ
    linarith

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
  intro δ hδ
  obtain ⟨M, hM⟩ := startDist_bit_profile hp0 hp1 hp hδ
  refine ⟨M, fun m hmM hm σ h hh x t => ?_⟩
  rw [rateStartDist_relabel hp0.le hp1.le hp0.le hp1.le hh]
  exact hM m hmM hm (h x) t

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
  have c : ∀ y : State (1 + 1), classLaw (m := 1) (fun _ => false) 1 y = if y 1 = true then (1 / 2 : ℝ) else 0 := by
    intro y
    unfold classLaw
    rw [pow_one]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    change y 1 = xor false (decide (1 % 2 = 1)) ↔ _
    simp
  have s1 : sweep (Equiv.refl (Fin (1 + 1))) true (fun _ => false) = ![true, true] := by decide
  have s2 : sweep (Equiv.refl (Fin (1 + 1))) false (fun _ => false) = ![false, true] := by decide
  have s3 : sweep (Equiv.swap (0 : Fin (1 + 1)) 1) true (fun _ => false) = ![true, true] := by decide
  have s4 : sweep (Equiv.swap (0 : Fin (1 + 1)) 1) false (fun _ => false) = ![true, true] := by decide
  have e1 : |1 - p - 1 / 2| = |p - 1 / 2| := by
    rw [← abs_neg]
    congr 1
    ring
  have e2 : |(0 : ℝ) - 1 / 2| = 1 / 2 := by
    rw [zero_sub, abs_neg]
    exact abs_of_pos (by norm_num)
  have e3 : |p + (1 - p) - 1 / 2| = 1 / 2 := by
    rw [show p + (1 - p) - 1 / 2 = (1 / 2 : ℝ) by ring]
    exact abs_of_pos (by norm_num)
  refine ⟨fun m hm σ τ t => ?_, ?_, ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · rw [worstDist_eq_baseDist hm hp0.le hp1 σ, worstDist_eq_baseDist hm hp0.le hp1 τ]
  · simp only [pow_one, c]
    rw [sum_state_two]
    unfold bitKernel
    rw [s1, s2]
    simp (decide := true) only [ite_true, ite_false, add_zero, zero_add, sub_zero, abs_zero]
    rw [e1]
    ring
  · simp only [pow_one, c]
    rw [sum_state_two]
    unfold bitKernel
    rw [s3, s4]
    simp (decide := true) only [ite_true, ite_false, add_zero, zero_add, sub_zero, abs_zero]
    rw [e2, e3]
    norm_num

end CutoffRuleCellularAutomatonDriven
