# Cutoff in boundary-driven Rule 54

This formalization uses Lean 4 (`v4.35.0`) and Mathlib `v4.35.0`.

## Setting

A row of `n ≥ 2` cells holds one bit in each cell. The update of a cell flips it if and only if at least one of its two neighbours is `1` (Rule 54). A sweep updates every cell once, in a fixed order, and one unit of time is one sweep. The neighbour beyond the last cell, the right wall, is always `1`. Put `m = n − 1`.

*Random bits.* The neighbour beyond the first cell is a new independent bit in each sweep, equal to `1` with probability `p`.

*Two rates.* More generally, whenever the second cell is `0`, the update of the first cell changes `0` to `1` with probability `a` and `1` to `0` with probability `b`, for `a, b ∈ [0,1]`. Random bits are the case `a = b = p`. Put `κ = a + b − 1`, and let `P` be the transition matrix of one sweep.

The states fall into two parity classes, and every sweep moves the chain from one class to the other. For `(a,b) ≠ (1,1)` we use an equilibrium law on each class. For `a = b < 1` it is uniform on the class. At `(1,1)` we choose no equilibrium law and leave the distances undefined. The distance `d_n(t)` is the total variation distance after `t` sweeps, from the worst start, to the equilibrium on the class occupied at that time. For `ε ∈ (0,1)` the mixing time `t_ε(n)` is the first `t` with `d_n(t) ≤ ε`.

## Results

The numbers of Theorems 1 to 4 are those of this package. The paper states their parts separately and numbers them differently.

Every theorem below holds for every update order, unless it names the base order `1, n, n−1, …, 2`.

- **Main claim** (`cutoff_right_wall_one`). Let `0 < p < 1` and `p ≠ 1/2`. For every `ε ∈ (0,1)` there is a constant `C`, depending on `p` and `ε` only, with `|t_ε(n) − n log n / log(1/|2p−1|)| ≤ C n` for all `n ≥ 2`.
- **Theorem 1** (`update_orders_conjugate`, `coordinates_deterministic`, `coordinates_bijective`, `transition_formula`). For each update order one bijection of the states turns its chain into the chain in the base order, for all `a, b ∈ [0,1]` at once. In the base order each state has coordinates, a word of `m` bits and a number `ρ`, and in terms of them `P^t(x,y)` is an explicit product of `m` entries of powers of a 2 × 2 matrix, or `0`.
- **Theorem 2** (`cutoff_two_rates`, `random_bit_profile`, `random_bit_profile_every_start`, `random_bit_limit_points`). Let `a, b ∈ [0,1)`, `(a,b) ≠ (0,0)` and `a + b ≠ 1`. Then `|t_ε(n) − n log n / log(1/|κ|)| ≤ C n` for all `n ≥ 2`, with `C` depending on `a`, `b` and `ε ∈ (0,1)` only. For random bits with `0 < p < 1` and `p ≠ 1/2`, `d_n(t)` is approximated as `n → ∞`, uniformly in `t`, by an explicit function with the error function in it. The distance from a single start `x` is approximated by the same kind of function, uniformly in `x` and `t`, and the function depends on `x` only through the clock `c(h(x))` of the relabelled start, which is `c(x)` in the base order. At the times `⌊m log m / log(1/|2p−1|) + θm⌋`, `θ` real, where a negative value is read as `0`, the limit points of `d_n` fill a closed interval of positive length, so there is no single limiting profile.
- **Theorem 3** (`sweep_diagonalizable`, `balanced_rates`). If `a, b ∈ [0,1]` and `a + b ≠ 1`, then `P` is diagonalizable over `ℂ`, and `μ^(2m)` is one of `κ^0, …, κ^m` for each eigenvalue `μ`. If also `0 < |κ| < 1`, the largest modulus below `1` of an eigenvalue is `|κ|^(1/(2m))`. If `a + b = 1`, then `d_n(t) = 0` for `t ≥ 3n − 4`. If also `0 < a < 1`, then `d_n(3n−5) > 0`, the only nonzero eigenvalues are `1` and `−1`, both simple, and the largest Jordan block at `0` has size `3n − 4`.
- **Theorem 4** (`absorbing_rate_bounds`, `cutoff_absorbing_rate`). Let one of `a`, `b` be `1` and the other one be `κ ∈ (0,1)`. Then `1 − exp(−m κ^(t/(2m)+3/2)) ≤ d_n(t) ≤ m κ^(t/(2m)−3/2)` for all `n ≥ 2` and `t ≥ 0`, and `|t_ε(n) − 2 n log n / log(1/κ)| ≤ C n`, with `C` depending on `κ` and `ε ∈ (0,1)` only.
- **All rates** (`rate_cases`). Every pair `a, b ∈ [0,1]` falls in exactly one of four cases: both rates `0` or both `1`, where `P` is a permutation matrix; `a + b = 1`; the rates of Theorem 2; the rates of Theorem 4.
- **The comparison step in the proof of Theorem 2** (`comparison_inequalities`, `comparison_exponential`). Let `a, b ∈ [0,1]`, not both `0` and not both `1`, and take the base order. The word process is a Markov chain on the words of `m` bits. In each step it drops the first letter, moves the others one place to the left, and draws a new last letter from the row of the 2 × 2 matrix that belongs to the dropped letter. The word of the row makes one such step in each sweep that starts with second cell `0`, and does not change in a sweep that starts with second cell `1`. So sweeps and steps are counted separately. Let `d` be the distance of the row from equilibrium after `t` sweeps from a start `x`, and `D` the distance of the word process from its product law after `J` steps from the word of `x`. Each of `d` and `D` is at most the other one plus the weight of an explicit set. There is a centre `J*`, depending on `x` and `t`, such that for every real `h ≥ 1`, `d ≤ D + 2 exp(−2h²/m)` if `J ≤ J* − h`, and `d ≥ D − exp(−2h²/m)` if `J ≥ J* + h`.

The remaining compared theorems are `random_bit_case`, `letter_chain`, `step_changes_class`, `equilibrium`, `equilibrium_equal_rates`, `distance_of_order`, `distance_example` and `random_bit_orders`. They treat the random-bit case, the matrix `K`, the equilibrium and the distances. The distance from the worst start, and with it the cutoff, is the same for every fixed order of updating the cells. From one and the same start the distance can depend on the order: for random bits with `0 < p < 1`, two cells, the start `00` and one sweep it is `|p − 1/2|` in the order `1, 2` and `1/2` in the order `2, 1`.

## What is checked

- **Compared statements:** `Challenge.lean` states the 24 compared theorems, with `sorry` as a placeholder for each proof. The library, which `Solution.lean` imports, proves all 24 under the same names. There is no `sorry` outside `Challenge.lean` and no `native_decide`, and the 24 proofs in the library use no axioms other than `propext`, `Classical.choice` and `Quot.sound`.
- **Cited results:** none is assumed as a hypothesis.
- **Tests:** `CutoffRuleCellularAutomatonDriven/Sanity.lean` gives an example for the hypotheses of each compared theorem that has any, and for every definition of `Challenge.lean` a test that holds and a test that fails.
- **Axioms:** `CutoffRuleCellularAutomatonDriven/Verify.lean` prints the axioms of each declaration explicitly listed there.
- Generated and checked by AI systems. No human mathematician has yet refereed the proof.
- **Companion page:** https://mathdiscoveries.org/results/cutoff-in-boundary-driven-rule-54

`BARRIERS.md` says what is not covered. `sources/lean-proof.md` compares the Lean proof with the written one, step by step.

## Where to look

| File | Content |
|---|---|
| `Challenge.lean` | The compared statements, with placeholders for their proofs, and the definitions they need |
| `Solution.lean` | The library, for the comparison with `Challenge.lean` |
| `CutoffRuleCellularAutomatonDriven/Defs.lean` | The definitions, the same as in `Challenge.lean` |
| `CutoffRuleCellularAutomatonDriven/Steps.lean`, `CutoffRuleCellularAutomatonDriven/Conjugacy.lean` | Single updates, sweeps, and the relabelling of update orders |
| `CutoffRuleCellularAutomatonDriven/Columns.lean`, `CutoffRuleCellularAutomatonDriven/BaseSweep.lean`, `CutoffRuleCellularAutomatonDriven/Coordinates.lean`, `CutoffRuleCellularAutomatonDriven/Words.lean` | Runs of the row in the base order, and the coordinates `ρ`, `w` and `c` |
| `CutoffRuleCellularAutomatonDriven/Transition.lean`, `CutoffRuleCellularAutomatonDriven/Letters.lean` | The exact transition probabilities and the 2 × 2 matrix `K` |
| `CutoffRuleCellularAutomatonDriven/Equilibrium.lean`, `CutoffRuleCellularAutomatonDriven/RandomBits.lean` | The equilibrium law, the distances and the random-bit case |
| `CutoffRuleCellularAutomatonDriven/Comparison.lean`, `CutoffRuleCellularAutomatonDriven/Tails.lean`, `CutoffRuleCellularAutomatonDriven/Concentration.lean` | Comparison of the row with a product of two-state chains |
| `CutoffRuleCellularAutomatonDriven/Normal.lean`, `CutoffRuleCellularAutomatonDriven/Limit.lean`, `CutoffRuleCellularAutomatonDriven/ProductLaw.lean`, `CutoffRuleCellularAutomatonDriven/Bias.lean`, `CutoffRuleCellularAutomatonDriven/Profile.lean` | The error function and the uniform approximation of the distance |
| `CutoffRuleCellularAutomatonDriven/Cutoff.lean`, `CutoffRuleCellularAutomatonDriven/BitProfile.lean`, `CutoffRuleCellularAutomatonDriven/LimitPoints.lean` | Theorem 2 for the base order |
| `CutoffRuleCellularAutomatonDriven/Annihilator.lean`, `CutoffRuleCellularAutomatonDriven/Spectrum.lean`, `CutoffRuleCellularAutomatonDriven/Balanced.lean` | Theorem 3 |
| `CutoffRuleCellularAutomatonDriven/Absorbing.lean` | Theorem 4 for the base order |
| `CutoffRuleCellularAutomatonDriven/Relaxation.lean`, `CutoffRuleCellularAutomatonDriven/WallZero.lean` | Remarks on the relaxation time and on a right wall `0` |
| `CutoffRuleCellularAutomatonDriven/Main.lean` | The 24 compared theorems |
| `CutoffRuleCellularAutomatonDriven/SmallCases.lean`, `CutoffRuleCellularAutomatonDriven/Sanity.lean` | Tests of the definitions and examples for the hypotheses |
| `CutoffRuleCellularAutomatonDriven/Verify.lean` | The axioms of each declaration explicitly listed there |

## Prior Work and Antecedents

Macauley and Mortveit prove (Proposition 5.4) that all orders of the same local updates give cycle equivalent maps if the dependency graph is a forest. `update_orders_conjugate` uses the same moves for a chain whose first cell is random. Prosen and Buča derive the leading decay modes of the boundary-driven Rule 54 chain for even length. For even `n ≥ 4` and random bits, the chain here is an extreme case of their conditional driving on `n + 2` sites. Their rates `α = β = 1 − p` and `γ = δ = 0` reset the first site to a fresh random bit and the last site to `1`, and these two sites play the part of the outer bits here. For `0 < |κ| < 1`, the written comparison adapts their leading-mode equations. Formal substitution of these rates gives `λ^(2(n−1)) = κ` or `λ^(2(n−1)) = κ^(n−2)`. The first kind has the larger modulus if `0 < |κ| < 1`. It is the largest modulus below `1` in `sweep_diagonalizable`, so that value is not counted as new in this case. The substitution alone does not show that their eigenvectors remain valid at these rates. The Lean proof derives the modulus from the exact transition probabilities for every `n ≥ 2` and all `a,b ∈ [0,1]` with `0 < |a+b−1| < 1`. For even `n` and random bits the chain is also an extreme case of the first model of Inoue and Takesue, on the same `n` cells: no emission or absorption, a left virtual cell that is `1` with probability `p`, and a right one that is always `1`. So its dynamics is not new in that case. Their stationary solution for arbitrary `ζ` and `η` assumes condition (48), which fails here. `BARRIERS.md` gives the parameters. The other works give context.

- Matthew Macauley and Henning S. Mortveit, *Cycle Equivalence of Graph Dynamical Systems*, arXiv:0802.4412; Nonlinearity 22 (2009), 421-436, doi:10.1088/0951-7715/22/2/010.
- Tomaž Prosen and Berislav Buča, *Exact matrix product decay modes of a boundary driven cellular automaton*, arXiv:1705.06645; Journal of Physics A 50 (2017), 395002, doi:10.1088/1751-8121/aa85a3.
- Tomaž Prosen and Carlos Mejía-Monasterio, *Integrability of a deterministic cellular automaton driven by stochastic boundaries*, arXiv:1512.01385; Journal of Physics A 49 (2016), 185003, doi:10.1088/1751-8113/49/18/185003.
- Atsuo Inoue and Shinji Takesue, *Two extensions of exact non-equilibrium steady states of a boundary driven cellular automaton*, arXiv:1806.07099; Journal of Physics A 51 (2018), 425001, doi:10.1088/1751-8121/aadc29.
- Berislav Buča, Juan P. Garrahan, Tomaž Prosen and Matthieu Vanicat, *Exact large deviation statistics and trajectory phase transition of a deterministic boundary driven cellular automaton*, arXiv:1901.00845; Physical Review E 100 (2019), 020103, doi:10.1103/PhysRevE.100.020103.
- Berislav Buča, Katja Klobas and Tomaž Prosen, *Rule 54: Exactly solvable model of nonequilibrium statistical mechanics*, arXiv:2103.16543; Journal of Statistical Mechanics (2021), 074001, doi:10.1088/1742-5468/ac096b.
- Chiara Paletta and Tomaž Prosen, *On the integrability structure of the deformed rule-54 reversible cellular automaton*, arXiv:2603.25424.
- Katja Klobas, Marko Medenjak, Tomaž Prosen and Matthieu Vanicat, *Time-dependent matrix product ansatz for interacting reversible dynamics*, arXiv:1807.05000; Communications in Mathematical Physics 371 (2019), 651-688, doi:10.1007/s00220-019-03494-5.
- Berislav Buča and Tomaž Prosen, *Strongly correlated non-equilibrium steady states with currents – quantum and classical picture*, arXiv:1710.08319; European Physical Journal Special Topics 227 (2018), 421-444, doi:10.1140/epjst/e2018-00100-9.
- Tomaž Prosen, *The Rule 54: Exactly solvable deterministic interacting model of transport*, Slides of a talk at ICTS, 21 November 2019. https://www.icts.res.in/sites/default/files/thm2019-2019-11-21-Tomaz-Prosen.pdf
- David A. Levin and Chandan Tankala, *Fast mixing of a randomized shift-register Markov chain*, arXiv:2109.05387; Journal of Applied Probability 60 (2023), 253-266, doi:10.1017/jpr.2022.37.
- Guan-Yu Chen and Takashi Kumagai, *Cutoffs for product chains*, arXiv:1701.06665; Stochastic Processes and their Applications 128 (2018), 3840-3879, doi:10.1016/j.spa.2018.01.002.
- Persi Diaconis and Arun Ram, *Analysis of systematic scan Metropolis algorithms using Iwahori-Hecke algebra techniques*, arXiv:math/0401318; Michigan Mathematical Journal 48 (2000), 157-190, doi:10.1307/mmj/1030132713.
- Eduardo J. Subelman, *On the class of Markov chains with finite convergence time*, Stochastic Processes and their Applications 4 (1976), 253-259, doi:10.1016/0304-4149(76)90013-2. Abstract only.
- Israel Brosh and Yigal Gerchak, *Markov Chains with finite convergence time*, Stochastic Processes and their Applications 7 (1978), 247-253, doi:10.1016/0304-4149(78)90044-3. Abstract only.
- Bo Lindqvist, *Ergodic Markov chains with finite convergence time*, Stochastic Processes and their Applications 11 (1981), 91-99, doi:10.1016/0304-4149(81)90024-7. Abstract only.
- Persi Diaconis, *The cutoff phenomenon in finite Markov chains*, Proceedings of the National Academy of Sciences 93 (1996), 1659-1664, doi:10.1073/pnas.93.4.1659. Cited from its bibliographic record.
- David A. Levin and Yuval Peres, with contributions by Elizabeth L. Wilmer, *Markov Chains and Mixing Times*, second edition, American Mathematical Society, 2017, doi:10.1090/mbk/107. Section 4.1 gives the definition of total variation distance used in `worstDist`, `rateStartDist` and `wordDistance`.
- Alexander Bobenko, Martin Bordemann, Charlie Gunn and Ulrich Pinkall, *On two integrable cellular automata*, Communications in Mathematical Physics 158 (1993), 127-134, doi:10.1007/BF02097234. Cited from its bibliographic record.
- Bernard Ycart, *Cutoff for samples of Markov chains*, ESAIM: Probability and Statistics 3 (1999), 89-106, doi:10.1051/ps:1999104.
- Persi Diaconis, Ronald L. Graham and John A. Morrison, *Asymptotic analysis of a random walk on a hypercube with many dimensions*, Random Structures and Algorithms 1 (1990), 51-72, doi:10.1002/rsa.3240010105. Cited from its bibliographic record.
- Yunjiang Jiang, *Cutoff and a Gaussian-shift profile for the Rudvalis shuffle*, arXiv:2611.01597.
- Danny Nam and Evita Nestoridi, *Cutoff for the cyclic adjacent transposition shuffle*, arXiv:1805.10508; Annals of Applied Probability 29 (2019), 3861-3892, doi:10.1214/19-AAP1495. Abstract only.
- Samira Arfaee and Bryan Wong, *Cutoff for q-deformed classical card shuffles in the type A Iwahori-Hecke algebra*, arXiv:2609.13570. Abstract only.
- Antonio Blanca and Md Tahmidur Rafid, *Mixing and cutoff for the systematic scan dynamics of the mean-field ferromagnetic Potts model*, arXiv:2607.09841. Abstract only.
- Ivan Z. Feng and J. E. Paguyo, *Gaussian limit profiles for cut-and-paste processes*, arXiv:2612.17338. Abstract only.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
