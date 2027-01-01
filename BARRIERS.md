# Scope of the formalization

`Challenge.lean` states the 24 compared theorems, with `sorry` as a placeholder for each proof, for the comparison by Comparator. The library, which `Solution.lean` imports, proves all 24 under the same names. None of them assumes a published result.

## Overlap with earlier work

These works are credited for methods and values. They are not hypotheses of any theorem.

- **Update orders.** Macauley and Mortveit, *Cycle Equivalence of Graph Dynamical Systems* (arXiv:0802.4412), prove in Proposition 5.4 that all update orders on a forest give cycle equivalent maps. `update_orders_conjugate` uses the same two moves, for a chain whose first cell is random, and gives one bijection for all rates.
- **The chain with random bits.** Inoue and Takesue, *Two extensions of exact non-equilibrium steady states of a boundary driven cellular automaton* (arXiv:1806.07099), study Rule 54 for even `n` with a random virtual cell beyond each end and with emission and absorption at the end cells. In their equations (10) to (19) put `α = β = γ = δ = 0`, `ζ = 1 − p` and `η = 0`. Then the matrices for emission and absorption are identities. The last cell flips in every step. The first cell flips surely if its neighbour is `1`, and with probability `p` if its neighbour is `0`. One time step is the sweep of this package on the same `n` cells, in the order `2, 4, …, n, 1, 3, …, n − 1`. So for even `n` and random bits the dynamics is not new. Their exact stationary solution for arbitrary `ζ` and `η` assumes condition (48), `α = 1 − β` and `γ = 1 − δ`, which fails at these values. They do not treat the distance to equilibrium.
- **Largest eigenvalue modulus.** Prosen and Buča, *Exact matrix product decay modes of a boundary driven cellular automaton* (arXiv:1705.06645), treat even lengths. For even `n ≥ 4` and random bits, their chain on `n + 2` sites with the rates `α = β = 1 − p` and `γ = δ = 0` has two end sites that play the part of the outer bits here. For `0 < |2p−1| < 1`, a formal substitution into their equations for the leading modes gives the largest modulus below `1` in `sweep_diagonalizable`, so this value is not counted as new in that case. The substitution alone does not show that their eigenvectors remain valid at these rates. The theorem covers every `n ≥ 2` and all rates with `0 < |a+b−1| < 1`, by a different proof.

## What the theorems do not cover

- **Right wall 0.** Every compared theorem about the row has the right wall `1`. `CutoffRuleCellularAutomatonDriven/WallZero.lean` shows how the return times change for the right wall `0`, and proves nothing about mixing there.
- **Rates that vary with the length.** The constant in `cutoff_right_wall_one` depends on `p` and `ε`, the one in `cutoff_two_rates` on `a`, `b` and `ε`, and the one in `cutoff_absorbing_rate` on `κ` and `ε`. No cutoff is stated for rates that change with `n`. The bounds in `absorbing_rate_bounds` and the statements of `balanced_rates` hold for each `n` separately, so there the rates may depend on `n`.
- **The cases p = 0, 1/2, 1.** For `p = 1/2` equilibrium is reached exactly after `3n − 4` sweeps and not after `3n − 5`, by `balanced_rates`. For `p = 0` and `p = 1` the sweep is a permutation of the states, by `rate_cases`.
- **A single limiting profile.** `random_bit_limit_points` shows that there is none at the times `⌊m log m / log(1/|2p−1|) + θm⌋`, where `m = n − 1` and a negative value is read as `0`, for random bits with `0 < p < 1` and `p ≠ 1/2`. For unequal rates `a, b < 1` with `a + b ≠ 1`, and for one rate `1` and the other one in `(0,1)`, the compared theorems locate the cutoff and give no limiting profile.

## How the statements are written

- The parity class of the chain with random bits is read off the last cell, which flips in every sweep because the right wall is `1`. `random_bit_case` proves for `p < 1` that this agrees with the class given by the number `c(x)`.
- An update order is compared with the base order through a bijection `h` of the states. The theorems about general rates hold for every bijection with the property in `update_orders_conjugate`, and that theorem shows that there is one.
- The size of the largest Jordan block at a number is the greatest length of a Jordan chain for it.

## Where the proof differs from the written one

The written proof uses Hoeffding's inequality, Lindeberg's theorem and the minimal polynomial. The Lean proof of Theorems 2 and 3 uses Chebyshev's inequality, characteristic functions with Lévy's convergence theorem from Mathlib, and explicit Jordan chains instead. The bounds that the written proof gets from Hoeffding's inequality are proved too, as `comparison_exponential`, but the Lean proof of Theorem 2 does not use them. `sources/lean-proof.md` lists every step.
