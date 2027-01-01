# Cutoff in the Rule 54 cellular automaton driven by random bits at one end

## Main claim

In the Rule 54 cellular automaton a cell flips when at least one neighbour is 1. Drive a row of n cells at one end by independent random bits, equal to 1 with probability p. We prove that for p other than 0, 1/2, 1 the chain shows cutoff: its distance to equilibrium drops abruptly from near one to near zero around time n log n / log(1/|2p-1|), within a window of order n. The distance from the worst start, and with it the cutoff, is the same for every update order that is kept fixed from sweep to sweep. From one and the same start the distances for two orders can differ. They agree once the start is relabelled as described under "Equilibrium and distance" in Section 3.

The precise form is Theorem 2(i) below with a = b = p, for every ε in (0,1) and all n ≥ 2. The right wall is fixed at 1, p is fixed, and one unit of time is one sweep of all n cells. The distance is the total variation distance, from the worst start, to the uniform law on the parity class occupied at that time. Since the right wall is 1, the last cell flips in every sweep, so this class consists of the states whose last cell is that of the start, flipped t times.

**Main claim, precise form.** Let 0 < p < 1 and p ≠ 1/2, with p fixed. For every ε in (0,1) there is a constant C, depending on p and ε only, such that for all n ≥ 2 and every update order the first time t_ε(n) at which d_n(t) ≤ ε satisfies | t_ε(n) − n log n / log(1/|2p−1|) | ≤ C n. Here the right wall is fixed at 1, time t is counted in sweeps, and d_n(t) is the total variation distance, from the worst start, to the uniform law on the parity class occupied at time t.

## 1. The chain

Let n ≥ 2 and m = n − 1. States are x = (x_1,…,x_n) ∈ {0,1}^n. The right wall is x_{n+1} = 1.

**One-site updates.** For 2 ≤ i ≤ n, U_i replaces x_i by x_i XOR (x_{i−1} OR x_{i+1}), using current bits (so U_n always flips x_n). The random update U_1 has parameters a, b ∈ [0,1]: if x_2 = 1, it flips x_1. If x_2 = 0, it changes x_1 = 0 to 1 with probability a, and x_1 = 1 to 0 with probability b (otherwise x_1 stays), independently of everything else.

**Sweep.** For a permutation π of {1,…,n}, one step of the chain applies U_{π(1)}, U_{π(2)}, …, U_{π(n)} in turn, with fresh randomness each step. P = P^π is the transition matrix (entry (x,y) is the probability of x → y).

**Random-bit case.** If a = b = p, then U_1 is "x_1 ← x_1 XOR (L OR x_2)" with Pr[L = 1] = p. So P = (1−p)P_0 + pP_1, where P_L is the permutation matrix of the deterministic sweep with walls x_0 = L, x_{n+1} = 1. The left bits L are independent from sweep to sweep.

**Notation.** κ = a + b − 1 (κ = 2p − 1 in the random-bit case), and K is the 2×2 stochastic matrix (rows and columns indexed by 0, 1)

K = [[a, 1−a], [1−b, b]], with eigenvalues 1 and κ.

If (a,b) ≠ (1,1), its stationary law ϖ is ϖ_0 = (1−b)/(1−κ), ϖ_1 = (1−a)/(1−κ). ‖·‖ is total variation distance, ‖μ−ν‖ = ½Σ|μ−ν|. log is the natural logarithm, {y} the fractional part, erf(s) = (2/√π)∫_0^s e^{−v²}dv.

## 2. Coordinates

Let π* = (1, n, n−1, …, 2) be the *base order*. For x ∈ {0,1}^n run the base-order chain from x. Let ρ(x) ≥ 0 be the first time t at which x_2 = 0 (times are counted in sweeps, and states are inspected between sweeps). Let w(x) = (w_0,…,w_{m−1}) be the values of x_1 at the first m times at which x_2 = 0. Put

c(x) = ρ(x) + w_1 + w_2 + … + w_{m−1}.

## 3. Statements

**Theorem 1 (exact t-step probabilities).**

(i) For every order π there is a bijection h_π of {0,1}^n with P^π(x,y) = P^{π*}(h_π(x), h_π(y)) for all x, y and all a, b.

(ii) ρ(x) and w(x) do not depend on the random choices. The map x ↦ (w(x),ρ(x)) is a bijection from {0,1}^n onto the set of pairs (w,ρ) with w ∈ {0,1}^m and 0 ≤ ρ ≤ 1 − w_{m−1} + w_0. Moreover 0 ≤ c(x) ≤ n − 1, and both bounds are attained.

(iii) For the base order, all a, b ∈ [0,1], all t ≥ 0 and all x, y, let J = (t − c(x) + c(y))/2. If J is a nonnegative integer, then

P^t(x,y) = Π_{i=0}^{m−1} K^{r_i}( w(x)_{(J+i) mod m}, w(y)_i ), r_i = ⌊(J+i)/m⌋.

Otherwise P^t(x,y) = 0.

**Equilibrium and distance.** Call E_0, E_1 the sets of x with c(x) even, odd. For the base order, by (iii), every step moves between them. For (a,b) ≠ (1,1) let ν(y) = Π_i ϖ_{w(y)_i}. For (a,b) = (1,1) no law ϖ is chosen, and neither ν nor the distances below are defined. If (a,b) ∉ {(0,0),(1,1)}, then ν is a probability measure on E_0 and on E_1, and νP^{π*} = ν. For a = b < 1 it equals 2^{−(n−1)} everywhere. For the base order put

d_x^{π*}(t) = ‖(P^{π*})^t(x,·) − ν restricted to {y : c(y) ≡ c(x) + t mod 2}‖.

For another order π fix a bijection h_π as in (i), put c^π = c∘h_π and ν^π = ν∘h_π, and define d_x^π(t) in the same way from P^π, c^π and ν^π. Then, by (i),

d_x^π(t) = d_{h_π(x)}^{π*}(t) for all x and t.

So the start has to be transported as well: at one and the same x the distances for two orders can differ. (Example: n = 2, a = b = ½, x = 00, t = 1. The distance is 0 for the order (1,2) and ½ for the order (2,1).) The maximum

d_n(t) = max_x d_x^π(t)

is the same for every order π.

**Theorem 2 (cutoff, both rates below 1).** Fix a, b ∈ [0,1) with (a,b) ≠ (0,0) and a + b ≠ 1. So 0 < |κ| < 1. Let every update order be allowed.

(i) For each ε ∈ (0,1) there is a constant C = C(a,b,ε) such that for all n ≥ 2 the mixing time t_ε(n) = min{t : d_n(t) ≤ ε} satisfies

| t_ε(n) − (n log n)/log(1/|κ|) | ≤ C n.

(ii) (Random-bit case.) Let a = b = p with p ∉ {0, ½, 1}, q = |2p − 1| and m = n − 1. Then

sup_{t ≥ 0} | d_n(t) − erf( √( m·g(t/(2m) − 1/4) / 8 ) ) | → 0 as n → ∞, where g(y) = q^{2⌊y⌋}·(1 − (1−q²){y}).

(iii) (No limiting profile.) In the setting of (ii) let θ ∈ ℝ and t_n(θ) = ⌊ m log m/log(1/q) + θm ⌋. A negative value of t_n(θ), which occurs for at most finitely many n, is read as 0. The set of limit points of the sequence d_n(t_n(θ)), n → ∞, is exactly the interval

[ erf(√(q^{θ−1/2}/8)), erf(√(H q^{θ−1/2}/8)) ], H = ((1−q²)/(2ℓ))·exp(2ℓ/(1−q²) − 1) > 1, ℓ = log(1/q).

**Theorem 3 (Jordan structure).** Let π be any update order.

(i) If a, b ∈ [0,1] and a + b ≠ 1, then P is diagonalizable over ℂ, and every eigenvalue λ satisfies λ^{2(n−1)} = κ^j for some j ∈ {0,…,n−1}. If moreover 0 < |κ| < 1, then the largest modulus below 1 of an eigenvalue of P is exactly |κ|^{1/(2(n−1))}.

(ii) If a + b = 1, then d_n(t) = 0 for all t ≥ 3n − 4. If moreover 0 < a < 1 (in particular in the random-bit case p = ½), then d_n(3n − 5) > 0, the only nonzero eigenvalues of P are 1 and −1, both simple, and the largest Jordan block of P at the eigenvalue 0 has size exactly 3n − 4.

**Theorem 4 (cutoff at twice the time, one rate equal to 1).** Let exactly one of a, b be equal to 1 and let the other one lie in (0,1). Then κ is the other rate, 0 < κ < 1, and ν gives mass 1 to a single state in each of E_0, E_1. For every update order, every n ≥ 2 and every t ≥ 0, with m = n − 1,

1 − exp( −m·κ^{t/(2m) + 3/2} ) ≤ d_n(t) ≤ m·κ^{t/(2m) − 3/2}.

Consequently, for each ε ∈ (0,1) there is C = C(κ,ε) such that for all n ≥ 2

| t_ε(n) − 2(n log n)/log(1/κ) | ≤ C n, t_ε(n) = min{t : d_n(t) ≤ ε}.

**All rates.** Every (a,b) ∈ [0,1]² falls in exactly one of these cases: (a,b) ∈ {(0,0),(1,1)}, where P is a permutation matrix; a + b = 1, where equilibrium is reached exactly after at most 3n − 4 steps (Theorem 3(ii)); a, b < 1 with (a,b) ≠ (0,0) and a + b ≠ 1, with cutoff at n log n/log(1/|κ|) (Theorem 2); exactly one rate equal to 1 and the other in (0,1), with cutoff at 2n log n/log(1/κ) (Theorem 4).
