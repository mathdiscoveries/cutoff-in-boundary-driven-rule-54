# Proofs

Notation and statements are in `target.md` (π is an update order, π* the base order, ϖ the stationary law of K). Throughout, m = n − 1. Until Lemma 1 is used, the order is the base order: U_1 first, then U_n, U_{n−1}, …, U_2.

**Idea.** Look at the chain only when x_2 = 0 before a sweep; only then is the random input used. In suitable coordinates the chain between such times is a cyclic shift of m bits, and the bit that passes the end is refreshed by one 2×2 matrix. The times between visits vary, but with the right wall equal to 1 their sum telescopes. So the clock is a function of the present state, and all t-step probabilities become explicit products.

## 1. All update orders are relabellings of one another

**Lemma 1.** Theorem 1(i) holds.

*Proof.* U_i and U_j commute if |i−j| ≥ 2, since neither changes a bit that the other reads. In matrix products the left factor acts first. We show that P^π is conjugate, by a permutation matrix not depending on a, b, to U_nU_{n−1}⋯U_1. As this holds for every π, any two orders are conjugate in this way.

Suppose that in the current word U_{i+1} precedes U_i for all i < l, and U_l precedes U_{l+1}, with 1 ≤ l < n. The only pair formed by a factor of index ≤ l and one of index > l that may fail to commute is (U_l, U_{l+1}), and there U_l comes first. So the factors of index ≤ l can be moved to the front, and the word equals KH, with K the part of index ≤ l and H the part of index > l. H does not contain U_1, so it is a permutation matrix independent of a, b. Since HK = H(KH)H^{−1}, we may pass to HK. Now U_{l+1} precedes U_l, and the relative orders of all other neighbouring pairs are unchanged. Repeating, we reach a word in which U_{i+1} precedes U_i for all i. It equals U_n⋯U_1: the factor U_n can be moved to the front, since the only factor that may fail to commute with it, U_{n−1}, comes after it; then continue with U_{n−1}. ∎

(For deterministic sequential maps such order equivalences are well known; here one bijection serves all a, b.)

## 2. Sections and return times

A state with x_2 = 0 is called a *section state*. If x_2 = 1 before a sweep, the sweep is deterministic: x_1 flips. If the new x_1 is 1, then x_2 is flipped to 0 at the end of the sweep.

**Lemma 2.** Start a sweep at a section state, and let v be the value of x_1 just after U_1. Let y′ be the value of x_1 at the next section state. The time between the two is 1 + v + y′. Also ρ(x) ≤ 2 for all x.

*Proof.* After U_1 we have x_2 = 0 and x_1 = v.
- v = 1: x_2 becomes 1. In the next sweep x_1 becomes 0. If x_2 becomes 0, the time is 2 and y′ = 0. If x_2 stays 1, then in the third sweep x_1 becomes 1 and x_2 becomes 0; the time is 3 and y′ = 1.
- v = 0: if x_2 stays 0, the time is 1 and y′ = 0. If x_2 becomes 1, then in the next sweep x_1 becomes 1 and x_2 becomes 0; the time is 2 and y′ = 1.

If x_2 = 1 and x_1 = 0, one sweep leads to x_2 = 0. If x_2 = 1 and x_1 = 1, then after one sweep x_1 = 0, and at most one more is needed. ∎

Write a section state as (x_1; r), r = (x_3,…,x_n). Let F_n map (v; r), the configuration just after U_1 at a section state, to the next section state (y′; r′). No randomness is used in between, so F_n: {0,1}^m → {0,1}^m is a deterministic map.

**Lemma 3.** (i) F_n is a bijection. (ii) F_2(v) = 1 − v. (iii) For n ≥ 3 there are bijections V, W of {0,1}^{m−1} such that, with id × V and id × W acting on coordinates 2,…,m and s the exchange of coordinates 1 and 2,

F_n = (id×W) ∘ s ∘ (id×V), F_{n−1} = V ∘ W.

*Proof.* (i) If U_1 leaves x_1 unchanged when x_2 = 0 (a = b = 0), the sweep is a permutation of {0,1}^n. F_n is then its first-return map to the set of section states. The first-return map of a permutation of a finite set to a subset is a bijection.

(ii) Let n = 2; U_2 always flips x_2. If v = 0: x_2 becomes 1; then x_1 becomes 1 and x_2 becomes 0, so y′ = 1. If v = 1: x_2 becomes 1; then x_1 becomes 0 and x_2 becomes 0, so y′ = 0.

(iii) A *pass* means applying U_n, U_{n−1},…,U_3 in this order with the current x_2. In a pass with x_2 = 1, x_3 flips.

*Definition of V.* Given (x_3;x_4,…,x_n), set x_2 = 0 and make a pass. If now x_3 = 0, stop, with Y = 0. If x_3 = 1, set x_2 = 1 and make another pass; x_3 becomes 0; stop, with Y = 1. The output is (Y; x_4,…,x_n).

*Definition of W.* Given (U; x_4,…,x_n), set x_3 = 0 and x_2 = U. If U = 0 do nothing. If U = 1 make a pass with x_2 = 1; then x_3 becomes 1. The output is (x_3;x_4,…,x_n), and its first entry is U.

*F_{n−1} = V∘W.* Consider the chain on the n − 1 sites x_2,…,x_n, with x_2 in the role of the first site. Start just after x_2 was updated at one of its section states, so x_3 = 0 and x_2 = U. If U = 0, W does nothing. If U = 1, the pass in W makes x_3 = 1, and then x_2 flips to 0. In both cases x_2 = 0 after W, x_2 has just been updated, and a pass is next. Now V: if the pass gives x_3 = 0, we are at a section state of this chain with x_2 = 0 = Y. If it gives x_3 = 1, then x_2 flips to 1 and the next pass gives x_3 = 0; we are at a section state with x_2 = 1 = Y. At the updates of x_2 in between, x_3 was 1, so no earlier section state occurred.

*Formula for F_n.* Start at a section state of the full chain just after U_1: x_2 = 0, x_1 = v, r arbitrary. The dynamics first performs V on r:
- If Y = 0, then x_2 = 0, x_1 = v, x_3 = 0, and x_2 is about to be updated.
- If Y = 1, then after the first pass x_2, seeing x_3 = 1, became 1; then x_1 flipped to 1 − v; then the second pass was made. Now x_3 = 0, x_2 = 1, x_1 = 1 − v, and x_2 is about to be updated.

Since x_3 = 0, x_2 is replaced by x_2 XOR x_1, which equals v in both cases; and x_1 = v XOR Y.
- If v = 0: x_2 = 0, so this is the next section state, with x_1 = Y. Here W, applied with U = v = 0, does nothing.
- If v = 1: x_2 = 1, so x_1 flips to v XOR Y XOR 1 = Y. The next pass is the pass of W with U = 1; it gives x_3 = 1, and x_2 flips to 0. This is the next section state, with x_1 = Y.

At all intermediate updates of x_1 we had x_2 = 1, so no section state was missed. In total (v; r) goes by V to (v; Y, r″), by s to (Y; v, r″), and by W to (y′; r′) with y′ = Y.

*Bijectivity.* F_{n−1} = V∘W is a bijection of a finite set by (i), so W is injective, hence bijective, and so is V. ∎

**Lemma 4.** For every n ≥ 2 there is a bijection θ_n of {0,1}^{m−1} such that Θ_n = id × θ_n satisfies Θ_nF_nΘ_n^{−1} = σ_m, where

σ_m(a_0,a_1,…,a_{m−1}) = (a_1,…,a_{m−1},1−a_0) (and σ_1(a_0) = 1 − a_0).

*Proof.* Induction on n. For n = 2 this is Lemma 3(ii). Let n ≥ 3. All conjugations below are by maps id × (bijection of coordinates 2,…,m). By Lemma 3, F_n is conjugate by id×W to s∘(id×V)∘(id×W) = s∘(id×F_{n−1}). By induction F_{n−1} = Θ_{n−1}^{−1}σ_{m−1}Θ_{n−1}, where Θ_{n−1}, placed on coordinates 2,…,m, fixes coordinate 2 and changes coordinates 3,…,m by a map not depending on coordinates 1 and 2. So id×Θ_{n−1} commutes with s, and F_n is conjugate to h = s∘(id×σ_{m−1}). With entries numbered 1,…,m,

h(a_1,…,a_m) = (a_3, a_1, a_4,…,a_m, 1−a_2) if m ≥ 3, h(a_1,a_2) = (1−a_2, a_1) if m = 2.

Let β(a) = (a_1,a_3,a_4,…,a_m,1−a_2) (β(a) = (a_1,1−a_2) if m = 2). This is a bijection of the form id × (bijection), and β(h(a)) = (a_3,…,a_m,1−a_2,1−a_1) = σ_m(β(a)) (for m = 2: (1−a_2,1−a_1) = σ_2(β(a))). ∎

## 3. The word process and the clock

Give the section state z = (x_1;r) the word Θ_n(z) ∈ {0,1}^m. Its first letter is x_1. U_1 changes only x_1, and Θ_n = id×θ_n, so U_1 replaces the first letter a_0 of the word by v and keeps the others. Then σ_m acts. So if the word at one section state is (u_j,u_{j+1},…,u_{j+m−1}), then the next word is (u_{j+1},…,u_{j+m}) with

u_{j+m} = 1 − v_j, (1)

where v_j is the value of x_1 after U_1. Given the past, v_j = 1 with probability a if u_j = 0, and 1 − b if u_j = 1. Hence

Pr[u_{j+m} = w | past, u_j = u] = K(u,w). (2)

Number the section states along a path from x by j = 0,1,2,…, let U_j = (u_j,…,u_{j+m−1}) be their words and T_j their times. The letter u_j is the value of x_1 at the j-th section time. So w(x) = (u_0,…,u_{m−1}) = U_0. This and ρ(x) = T_0 are determined by x, because sweeps with x_2 = 1 are deterministic. For a section state z, w(z) = Θ_n(z) and ρ(z) = 0. For general x, w(x) = w(z) where z is the first section state reached.

By Lemma 2 and (1),

T_{j+1} − T_j = 1 + v_j + u_{j+1} = 2 + u_{j+1} − u_{j+m}. (3)

For a word W = (W_0,…,W_{m−1}) put |W|′ = W_1 + … + W_{m−1}. Summing (3), Σ_{i=1}^{j}u_i − Σ_{i=m}^{j+m−1}u_i = Σ_{i=1}^{m−1}u_i − Σ_{i=j+1}^{j+m−1}u_i. Therefore

**T_j = 2j + c(x) − |U_j|′.** (4)

This is the main point: the time of the j-th section state is a function of j, x and the present word.

**Proof of Theorem 1(ii).** Sweeps restricted to {x_2 = 1} are deterministic and injective (they agree there with the permutation of Lemma 3(i)). So a state x with ρ(x) = ρ is recovered from its first section state z by going ρ steps back through states with x_2 = 1, and x ↦ (w(x),ρ(x)) is injective. For a given z with word w, consider the permutation S of Lemma 3(i) (a = b = 0). Going back from z along S, we meet states with x_2 = 1 until the preceding section state. Their number is T_{j+1} − T_j − 1 = 1 + u_{j+1} − u_{j+m}, where (u_{j+1},…,u_{j+m}) = w; that is

e(w) := 1 − w_{m−1} + w_0. (5)

Every state with x_2 = 1 and first section state z lies on this backward path: its backward S-orbit meets a section state since S has finite order. So the values of ρ occurring for w are exactly 0,1,…,e(w).

Clearly c ≥ 0, with c = 0 for w = 0^m, ρ = 0. For m = 1, c = ρ ≤ e(w) = 1. For m ≥ 2, c ≤ 1 − w_{m−1} + w_0 + Σ_{i=1}^{m−1}w_i = 1 + w_0 + Σ_{i=1}^{m−2}w_i ≤ m. For w = 1^m, ρ = 1 we get c = m, for every m ≥ 1. ∎

**Proof of Theorem 1(iii).** By (2) the subsequences (u_{i+rm})_r, 0 ≤ i < m, are independent Markov chains with transition matrix K, started at u_i = w(x)_i. The letter u_{J+i} belongs to the class of (J+i) mod m and has been refreshed r_i = ⌊(J+i)/m⌋ times. So for every integer J ≥ 0

Pr_x[U_J = w] = Π_{i=0}^{m−1}K^{r_i}(w(x)_{(J+i) mod m}, w_i). (6)

It remains to show: if J = (t − c(x) + c(y))/2 is a nonnegative integer, then {X_t = y} = {U_J = w(y)}, and otherwise Pr_x[X_t = y] = 0.

Let X_t = y. The first section state at or after time t has some index j ≥ 0, time T_j = t + ρ(y) and word w(y). By (4), t + ρ(y) = 2j + c(x) − |w(y)|′, i.e. j = J. So J is a nonnegative integer and U_J = w(y).

Conversely let J be a nonnegative integer and U_J = w(y). By (4), T_J = 2J + c(x) − |w(y)|′ = t + ρ(y). If ρ(y) = 0, then X_t is the section state with word w(y), which is y. Let ρ(y) ≥ 1. The states just before T_J have x_2 = 1. Their number is e(w(y)) ≥ ρ(y) if J ≥ 1 (by (3), (5) and Theorem 1(ii)), and T_0 = ρ(x) = t + ρ(y) ≥ ρ(y) if J = 0. Going back ρ(y) steps from the section state through states with x_2 = 1 gives a unique state, namely y. So X_t = y. ∎

**Equilibrium.** A step has t = 1, so c changes parity. This holds for all a, b ∈ [0,1]. The measure ν and the distances d_x^π(t), d_n(t) are defined for (a,b) ≠ (1,1) only. For (a,b) = (1,1) the matrix K is the identity, every probability vector on {0,1} is stationary for it, and none of them is singled out as ϖ. No theorem uses ν or a distance at (1,1): Theorems 2, 3(ii) and 4 exclude this pair, and Theorems 1 and 3(i) mention neither. Let (a,b) ∉ {(0,0),(1,1)}, so |κ| < 1 and K^r(u,w) → ϖ_w. For t → ∞ with t ≡ c(y) − c(x) mod 2, (6) gives P^t(x,y) → ν(y). As a limit of probability vectors on a finite set, ν is a probability measure on each class E_ε, and passing to the limit in P^{t+1} = P^tP gives

ν|_{E_ε}·P = ν|_{E_{1−ε}}. (7)

So νP = ν. If a = b < 1, then 1 − κ = 2(1 − a) > 0, so ϖ = (½,½) and ν ≡ 2^{−m}. This includes a = b = 0. There too ν is a probability measure on each class and (7) holds: the classes do not depend on a, b, so by the case a = b = ½ each has 2^m states, and P is a permutation matrix that maps each class into the other, hence onto it. By (7), d_x(t) and d_n(t) are nonincreasing in t.

*Other orders.* Let (a,b) ≠ (1,1), and let h = h_π be the bijection of Theorem 1(i), c^π = c∘h, ν^π = ν∘h. Then (P^π)^t(x,y) = (P^{π*})^t(h(x),h(y)), ν^π(y) = ν(h(y)), and c^π(y) ≡ c^π(x) + t means c(h(y)) ≡ c(h(x)) + t. Summing over y and substituting y′ = h(y) gives d_x^π(t) = d_{h(x)}^{π*}(t). As h is a bijection, the maximum over x does not depend on π. At a fixed x the two distances can differ. Let n = 2, a = b = ½, x = 00, t = 1. In the order (1,2), x_1 becomes a uniform bit v and then x_2 becomes 1. The state (v,1) is uniform on the two states with x_2 = 1, which form the class E_1, so the distance is 0. In the order (2,1), x_2 becomes 1 and then x_1 flips to 1. The state is 11 with certainty, while the equilibrium gives mass ½ to each of two states, so the distance is ½. The two distances differ for every random-bit rate: let a = b = p with 0 < p < 1, and again n = 2, x = 00, t = 1. In the order (1,2) the state is 11 with probability p and 01 with probability 1 − p, so the distance to the uniform law on {01, 11} is |p − ½| < ½. In the order (2,1) the state is again 11 with certainty, and the distance is ½. So it is the maximum over all starts, and not the distance from each single start, that is the same for all orders. From now on d_x(t) refers to the base order.

*The classes and the last cell.* For every order π, every x ∈ {0,1}^n and every t ≥ 0,

{y : c^π(y) ≡ c^π(x) + t mod 2} = {y : y_n ≡ x_n + t mod 2}. (7′)

To see this, note first that c, h_π and hence c^π do not depend on a, b. So we may compute with a = b = ½, where all entries of K^r, r ≥ 1, are ½. Let x, y be any two states, and choose t ≥ 3m with t ≡ c^π(y) − c^π(x) mod 2. Then J = (t − c^π(x) + c^π(y))/2 is an integer, and J ≥ m because 0 ≤ c^π ≤ m. So all r_i ≥ 1, and Theorem 1(i) and (iii) give (P^π)^t(x,y) = P^t(h(x),h(y)) = 2^{−m} > 0. Thus y can be reached from x in t sweeps. Every sweep, in any order, applies U_n exactly once; U_n always flips the last cell, since x_{n+1} = 1, and no other update changes the last cell. Hence y_n ≡ x_n + t ≡ x_n + c^π(y) − c^π(x) mod 2. So c^π(y) − y_n ≡ c^π(x) − x_n mod 2 for all x and y, which is (7′).

Now let a = b = p with 0 < p < 1. Then ν^π ≡ 2^{−m}, so by (7′) the equilibrium on the class occupied at time t is the uniform law on the 2^m states whose last cell is x_n flipped t times. So the distance d_n(t) of Theorem 2 is, for a = b = p, the distance in the Main claim, and by the paragraph on other orders it is the same for every update order. If also p ≠ ½, then a, b ∈ [0,1), (a,b) ≠ (0,0), a + b ≠ 1 and κ = 2p − 1, and the Main claim is Theorem 2(i) for a = b = p.

## 4. Comparison with independent bits

From here to the end of Section 6, a, b ∈ [0,1), (a,b) ≠ (0,0). So ϖ_0, ϖ_1 > 0 and |κ| < 1. Let ϖ^m be the product measure on {0,1}^m, and

D_x(J) = ‖Law_x(U_J) − ϖ^m‖, J = 0,1,2,….

By (6), Law_x(U_J) is a product of m laws on {0,1}. Since ϖK = ϖ, ϖ^m is stationary for the word process. Let E be the class {y : c(y) ≡ c(x)+t}, and J(y) = (t − c(x) + c(y))/2 for y ∈ E.

**Proposition 3.** For all x, all t ≥ 0 and all integers J ≥ 0:

(U) d_x(t) ≤ D_x(J) + ν{y ∈ E : J(y) < J};
(L) D_x(J) ≤ d_x(t) + ϖ^m{W : 2J + c(x) − |W|′ < t}.

*Proof of (U).* Let λ = Law_x(U_J), let 𝒦 be the transition matrix of the word process, and for y ∈ E with J(y) ≥ J put Q(W,y) = 𝒦^{J(y)−J}(W,w(y)). By Theorem 1 and stationarity of ϖ^m,

P^t(x,y) = Σ_Wλ(W)Q(W,y), ν(y) = ϖ^m(w(y)) = Σ_Wϖ^m(W)Q(W,y).

*Claim:* Σ_yQ(W,y) ≤ 1 for every W, the sum over y ∈ E with J(y) ≥ J. Let z be the section state with word W, so c(z) = |W|′, and s = t − c(x) − 2J + |W|′. Then (s − c(z) + c(y))/2 = J(y) − J. If s ≥ 0, Theorem 1 gives Q(W,y) = P^s(z,y), and the claim follows. Let s < 0 and Q(W,y) > 0. Put j = J(y) − J. There is a path from z with U_j = w(y), and by (4) its j-th section time is 2j + |W|′ − |w(y)|′ = s + ρ(y). If j ≥ 1, this time is at least the last return time 1 + e(w(y)), so ρ(y) ≥ 1 + e(w(y)) − s > e(w(y)), contradicting Theorem 1(ii). So j = 0, w(y) = W and ρ(y) = −s. This is at most one y, and Q(W,y) = 1. The claim is proved.

Hence d_x(t) = Σ_{y∈E}(ν(y) − P^t(x,y))^+ ≤ ν{y ∈ E : J(y) < J} + Σ_W(ϖ^m(W) − λ(W))^+Σ_yQ(W,y), which gives (U).

*Proof of (L).* For a word W let z_W be the section state with word W and T(W) = 2J + c(x) − |W|′. Let 𝒲 = {W : T(W) ≥ t}. By Theorem 1 with time T(W) ≥ 0, Law_x(U_J)(W) = P^{T(W)}(x,z_W) for W ∈ 𝒲. Put G(y,W) = P^{T(W)−t}(y,z_W). Then for W ∈ 𝒲

λ(W) = Σ_{y∈E}P^t(x,y)G(y,W), ϖ^m(W) = ν(z_W) = Σ_{y∈E}ν(y)G(y,W),

the last by (7), as c(z_W) = |W|′ ≡ c(x) + T(W). By Theorem 1, G(y,W) = Pr_y[U_{J′} = W] with J′ = (T(W) − t − c(y) + |W|′)/2 = (2J + c(x) − t − c(y))/2, or 0 if J′ < 0. J′ does not depend on W, so Σ_{W∈𝒲}G(y,W) ≤ 1. Therefore

D_x(J) = Σ_W(ϖ^m(W) − λ(W))^+ ≤ ϖ^m(𝒲^c) + Σ_{y∈E}(ν(y) − P^t(x,y))^+. ∎

Put J*_x(t) = (t − c(x) + ϖ_1m)/2.

**Corollary 4.** For real h ≥ 1:
d_x(t) ≤ D_x(J) + 2e^{−2h²/m} for integers 0 ≤ J ≤ J*_x(t) − h, and d_x(t) ≥ D_x(J) − e^{−2h²/m} for integers J ≥ max(0, J*_x(t) + h).

*Proof.* Under ϖ^m, |W|′ is a sum of m − 1 independent Bernoulli(ϖ_1) variables. For given w at most two values ρ ∈ {0,1,2} have the parity required by E, so ν{y ∈ E : w(y) ∈ B} ≤ 2ϖ^m(B). If J ≤ J* − h and J(y) < J, then |w(y)|′ ≤ c(y) < 2J − t + c(x) ≤ ϖ_1m − 2h, so |w(y)|′ lies below its mean (m−1)ϖ_1 by more than 2h − ϖ_1 ≥ h. If J ≥ J* + h and 2J + c(x) − |W|′ < t, then |W|′ > ϖ_1m + 2h, above the mean by more than h. In both cases Hoeffding's inequality bounds the probability by e^{−2h²/m} (for m = 1 the events are empty). ∎

## 5. The distance of the product measures

Let also κ ≠ 0. Put φ(0) = √(ϖ_1/ϖ_0), φ(1) = −√(ϖ_0/ϖ_1). Then Σϖ_wφ(w) = 0, Σϖ_wφ(w)² = 1, Kφ = κφ, and K^r(u,w) = ϖ_w(1 + κ^rφ(u)φ(w)). Let M = max|φ| ≥ 1, μ_0 = min φ² > 0, and

S_x(J) = Σ_{i=0}^{m−1}β_i², β_i = κ^{r_i}φ(w(x)_{(J+i) mod m}), r_i = ⌊(J+i)/m⌋.

Let ψ(S) = erf(√(S/8)), ψ(∞) = 1.

**Lemma 5.** sup_{x, J≥0}|D_x(J) − ψ(S_x(J))| → 0 as m → ∞.

*Proof.* By (6), the density of Law_x(U_J) with respect to ϖ^m is Λ(W) = Π_i(1 + β_iφ(W_i)), and D_x(J) = E(1−Λ)^+, with W_i independent of law ϖ. If the lemma fails, there are m → ∞, x and J with S = S_x(J) → S_∞ ∈ [0,∞] and |D_x(J) − ψ(S)| bounded away from 0.

*S_∞ = 0.* D ≤ ½(E Λ² − 1)^{1/2} = ½(Π(1+β_i²) − 1)^{1/2} ≤ ½(e^S − 1)^{1/2} → 0 = ψ(0).

*S_∞ = ∞.* Let Y = Σβ_iφ(W_i). Under ϖ^m it has mean 0 and variance S. Under Law_x(U_J), φ(W_i) has mean β_i and second moment ≤ M², so Y has mean S and variance ≤ M²S. By Chebyshev, Y ≥ S/2 has probability ≤ 4/S under ϖ^m, and Y < S/2 has probability ≤ 4M²/S under Law_x(U_J). So D ≥ 1 − 4(1+M²)/S → 1.

*0 < S_∞ < ∞.* Let R = ⌊J/m⌋. All r_i ∈ {R,R+1}, so S ≥ mμ_0κ^{2R+2} and max|β_i| ≤ M|κ|^R ≤ (M/|κ|)√(S/(mμ_0)) → 0. So, uniformly in W,
log Λ = Σβ_iφ(W_i) − ½Σβ_i²φ(W_i)² + O(M³max|β_i|·S).
The second sum has mean S and variance ≤ M⁴S·max β_i² → 0. The first is a sum of independent centred terms, bounded by M max|β_i| → 0, with total variance S. By Lindeberg's theorem log Λ converges in law to G ~ N(−S_∞/2, S_∞). As v ↦ (1−e^v)^+ is bounded and continuous, D → E(1−e^G)^+. This is the total variation distance between N(0,1) and N(√S_∞,1), i.e. 2Φ(√S_∞/2) − 1 = erf(√(S_∞/8)), with Φ the standard normal distribution function.

Each case contradicts the assumption, as ψ is continuous on [0,∞]. ∎

**Lemma 6.** There is C_0 = C_0(a,b) with 1 − C_0/m ≤ S_x(J+1)/S_x(J) ≤ 1 for all x, J. Also μ_0κ²·m|κ|^{2J/m} ≤ S_x(J) ≤ M²κ^{−2}·m|κ|^{2J/m}.

*Proof.* Passing from J to J+1 multiplies by κ² the term of the residue class J mod m and changes no other. That term is at most M²κ^{2R}, while S_x(J) ≥ mμ_0κ^{2R+2}, R = ⌊J/m⌋. The second claim follows from J/m − 1 < r_i < J/m + 1. ∎

**Proposition 7.** sup_{x, t≥0}|d_x(t) − ψ(S_x(max(0,⌊J*_x(t)⌋)))| → 0 as m → ∞.

*Proof.* Let h = m^{2/3} and J_0 = max(0,⌊J*⌋). If J* ≥ h, use Corollary 4 with J_− = ⌊J*−h⌋ and J_+ = ⌈J*+h⌉. If J* < h, use only J_+ = max(0,⌈J*+h⌉) for the lower bound; for the upper bound use d_x ≤ 1, and note that J_0 < h ≤ m gives S_x(J_0) ≥ mμ_0κ² → ∞, so ψ(S_x(J_0)) → 1 uniformly. The error terms e^{−2h²/m} = e^{−2m^{1/3}} tend to 0. By Lemma 5, D_x(J_±) may be replaced by ψ(S_x(J_±)). As |J_± − J_0| ≤ h + 2, Lemma 6 shows that S_x(J_±)/S_x(J_0) → 1 uniformly. Finally v ↦ ψ(e^v) is uniformly continuous on ℝ, being continuous with limits at ±∞. ∎

## 6. Proof of Theorem 2

By Theorem 1(i) it suffices to treat the base order.

**(i)** Let L = log(1/|κ|). Fix ε. As 0 ≤ c(x) ≤ m, |J*_x(t) − t/2| ≤ m/2. For t = m log m/L + θm with t ≥ 2m we have J* ≥ m/2, hence max(0,⌊J*⌋) = ⌊J*⌋, and Lemma 6 gives

C_1^{−1}|κ|^θ ≤ S_x(⌊J*_x(t)⌋) ≤ C_1|κ|^θ, (8)

with C_1 = C_1(a,b), since m|κ|^{t/m} = |κ|^θ. Choose θ_+ > 0 and θ_− < 0 with ψ(C_1|κ|^{θ_+}) < ε/2 and ψ(C_1^{−1}|κ|^{θ_−}) > (1+ε)/2. For all large m, Proposition 7 gives d_n(t) < ε at t = ⌈m log m/L + θ_+m⌉ and d_n(t) > ε at t = ⌊m log m/L + θ_−m⌋ (rounding t changes θ by at most 1/m, which is harmless by the strict inequalities). Since d_n is nonincreasing, |t_ε(n) − m log m/L| ≤ C′m for m ≥ m_0. For the finitely many n with m < m_0, t_ε(n) is finite because d_n(t) → 0, so the bound holds after enlarging C′. Finally |n log n − m log m| ≤ 1 + log n ≤ 2n. ∎

**(ii)** Now ϖ_0 = ϖ_1 = ½ and φ = ±1, so S_x(J) does not depend on w(x). Write J = Rm + l, 0 ≤ l < m. Then l of the r_i equal R + 1 and m − l equal R. So

S_x(J) = q^{2R}(m − l + lq²) = m·g(J/m).

g is continuous and nonincreasing: on [R,R+1] it interpolates linearly between q^{2R} and q^{2R+2}. For real y ≤ y′, |log g(y) − log g(y′)| ≤ q^{−2}|y−y′|. So in Proposition 7 the integer ⌊J*⌋ may be replaced by J* when J* ≥ 0. When J* < 0, both m·g(J*/m) and S_x(0) are ≥ m, and both values of ψ tend to 1 uniformly. Hence

sup_{x,t}|d_x(t) − ψ(m·g(J*_x(t)/m))| → 0, J*_x(t)/m = (t − c(x))/(2m) + 1/4.

ψ(m·g(·)) is nonincreasing, so the maximum over x is attained at the largest c(x), which is m by Theorem 1(ii). There J*/m = t/(2m) − 1/4. A uniform approximation of d_x for all x carries over to the maximum over x. ∎

**(iii)** Let ℓ = log(1/q). The number m log m/ℓ + θm = m(log m/ℓ + θ) is nonnegative exactly when m ≥ q^θ. So its integer part is negative for at most finitely many n, for which t_n(θ) is read as 0. Finitely many terms do not affect the limit points of a sequence, so let m ≥ q^θ from here on; then t_n(θ) = ⌊m log m/ℓ + θm⌋ ≥ 0. Let t = t_n(θ) and y_n = t/(2m) − 1/4 = log m/(2ℓ) + θ/2 − 1/4 + O(1/m). Then g(y) = q^{2y}η({y}) with η(f) = q^{−2f}(1 − (1−q²)f), and m q^{2y_n} = q^{θ−1/2}(1 + O(1/m)). By (ii),

d_n(t_n(θ)) = ψ(q^{θ−1/2}η({y_n})) + o(1).

η(0) = 1 and η(f) → 1 as f → 1, so η is a continuous function on ℝ/ℤ. As y_n → ∞ and y_{n+1} − y_n → 0, the points y_n mod 1 are dense in ℝ/ℤ and every point of ℝ/ℤ is a limit point. So the set of limit points of d_n(t_n(θ)) is exactly the image of ψ(q^{θ−1/2}η). On [0,1], log η(f) = 2ℓf + log(1 − (1−q²)f) is strictly concave and vanishes at both ends. So the minimum of η is 1, and its maximum is at f* = 1/(1−q²) − 1/(2ℓ), where 1 − (1−q²)f* = (1−q²)/(2ℓ) and q^{−2f*} = exp(2ℓ/(1−q²) − 1). The maximum is H > 1. As ψ is continuous and increasing, the image is the stated interval. ∎

## 7. Proof of Theorem 3

By Theorem 1(i), P^π and P^{π*} are conjugate, so take the base order.

**(i)** Let κ ≠ 0. P is the product of U_1 and permutation matrices. U_1 is block diagonal with blocks [[0,1],[1,0]] (x_2 = 1) and [[1−a,a],[b,1−b]] (x_2 = 0), of determinants −1 and −κ. So P is invertible.

If |κ| = 1, then a = b ∈ {0,1}, P is a permutation matrix, hence diagonalizable. By (iii) of Theorem 1, replacing t by t + 2m replaces J by J + m and each r_i by r_i + 1. For κ = −1 (a = b = 0), K exchanges 0 and 1 and K² = I, so for large t we get P^{t+4m} = P^t. As P is invertible, P^{4m} = I and λ^{2m} = ±1 ∈ {κ^0,κ^1}. For κ = 1 (a = b = 1), K = I, and in the same way P^{2m} = I.

Let 0 < |κ| < 1. Then K^r = Π + κ^r(I − Π), where both rows of Π are (ϖ_0,ϖ_1). Fix x, y and t_0 so large that J ≥ 0 for all x, y at all times ≥ t_0. By Theorem 1, for k = 0,1,2,…, P^{t_0+2mk}(x,y) is either 0 for all k, or a product of m factors of the form A_i + B_iκ^k. So it is a linear combination of the sequences k ↦ κ^{jk}, 0 ≤ j ≤ m. With f(X) = Π_{j=0}^m(X − κ^j) this gives P^{t_0}f(P^{2m}) = 0. As P is invertible, f(P^{2m}) = 0. The polynomial f(X^{2m}) has distinct roots, because the numbers κ^j, 0 ≤ j ≤ m, are distinct and nonzero. Hence P is diagonalizable, and its eigenvalues satisfy λ^{2m} = κ^j for some 0 ≤ j ≤ m.

*Largest modulus below 1, for 0 < |κ| < 1.* The possible moduli below 1 are |κ|^{j/(2m)}, 1 ≤ j ≤ m, so it suffices to find an eigenvalue with λ^{2m} = κ. Take y = x and t = 2mR in Theorem 1(iii), with R ≥ 0 an integer. Then J = mR, all r_i = R, and with w = w(x)

P^{2mR}(x,x) = Π_{i=0}^{m−1}( ϖ_{w_i} + (1−ϖ_{w_i})κ^R ). (9)

This is a linear combination of the sequences R ↦ κ^{jR}, 0 ≤ j ≤ m, in which κ^R has the coefficient Σ_i(1−ϖ_{w_i})Π_{l≠i}ϖ_{w_l}. If ϖ_0, ϖ_1 > 0, this coefficient is positive for every w. If one ϖ_u is 0, so that ϖ_{1−u} = 1, choose x such that w has exactly one letter u; the coefficient is then 1. On the other hand P^{2m} is diagonalizable with eigenvalues among the κ^j, so P^{2mR}(x,x) = Σ_j c_jκ^{jR} for all R ≥ 0 with c_j = 0 whenever κ^j is not an eigenvalue of P^{2m}. Sequences R ↦ μ^R with distinct nonzero μ are linearly independent, so c_1 is the positive coefficient above. Hence κ is an eigenvalue of P^{2m}, and P has an eigenvalue λ with λ^{2m} = κ. ∎

**(ii)** Let κ = 0, i.e. b = 1 − a. Then both rows of K are (a,1−a) = (ϖ_0,ϖ_1), and K^r = K for r ≥ 1.

Let t ≥ 3m − 1 and y ∈ E. Then 2J(y) = t − c(x) + c(y) ≥ 3m − 1 − m = 2m − 1. As 2J(y) is even, J(y) ≥ m. So all r_i ≥ 1 and P^t(x,y) = ν(y). Hence d_n(t) = 0 for t ≥ 3m − 1 = 3n − 4.

From here on let 0 < a < 1, so that ϖ_0, ϖ_1 > 0 and ν > 0 everywhere. By the previous paragraph P^{t+2} = P^t for t ≥ 3m − 1, and the minimal polynomial of P divides X^{3m−1}(X² − 1).

Let t = 3m − 2. Take x with w(x) = 1^m, ρ(x) = 1, so c(x) = m, and y with w(y) = 0^m, ρ(y) = 0, so c(y) = 0. Then J = m − 1, r_0 = 0, and the factor for i = 0 is K^0(w(x)_{m−1}, w(y)_0) = K^0(1,0) = 0. So P^{3m−2}(x,y) = 0, while ν(y) > 0 and c(y) ≡ c(x) + t. Thus d_n(3n−5) > 0. Also P^{3m}(x,y) = ν(y) ≠ 0, so P^{3m−2}(P² − I) ≠ 0. So the exponent of X in the minimal polynomial is exactly 3m − 1, and this is the size of the largest Jordan block at 0. Finally, for t ≥ 3m − 1 the matrix P^t has rank 2, its rows being ν|_{E_0} and ν|_{E_1}. So the nonzero eigenvalues have total multiplicity 2. They are 1, with left eigenvector ν, and −1, with left eigenvector ν|_{E_0} − ν|_{E_1} by (7). ∎

## 8. Proof of Theorem 4

By Theorem 1(i) take the base order. Let exactly one of a, b be 1 and the other one lie in (0,1). Then κ = a + b − 1 is the other rate and L := log(1/κ) > 0. If a = 1, let u* = 0; if b = 1, let u* = 1. In both cases K(u*,u*) = 1, ϖ_{u*} = 1 and ϖ_{1−u*} = 0, and K^r = Π + κ^r(I − Π) gives

K^r(u*,u*) = 1, K^r(1−u*,u*) = 1 − κ^r, r ≥ 0. (10)

So ν(y) = 1 if w(y) = w* := (u*,…,u*), and ν(y) = 0 otherwise. By (5), e(w*) = 1, so exactly two states have w(y) = w*, with ρ = 0 and ρ = 1. Their values of c differ by 1, so each of E_0, E_1 contains one of them.

Fix x and t, and let y be the one in the class of c(x) + t. The equilibrium on this class is the point mass at y, so d_x(t) = 1 − P^t(x,y). Let J = (t − c(x) + c(y))/2, an integer. By Theorem 1(iii) and (10), if J < 0 then d_x(t) = 1, and if J ≥ 0 then

d_x(t) = 1 − Π_{i : w(x)_{(J+i) mod m} ≠ u*}(1 − κ^{r_i}), r_i = ⌊(J+i)/m⌋. (11)

*Upper bound.* If J < 0, then t < c(x) − c(y) ≤ m and mκ^{t/(2m)−3/2} > mκ^{−1} > 1. If J ≥ 0, then r_i > J/m − 1 ≥ (t−m)/(2m) − 1 = t/(2m) − 3/2, because c(x) ≤ m and c(y) ≥ 0. As 1 − Π(1−s_i) ≤ Σs_i for s_i ∈ [0,1], (11) gives d_x(t) ≤ mκ^{t/(2m)−3/2}.

*Lower bound.* Take x with w(x) = (1−u*,…,1−u*) and ρ(x) = 0. If J < 0, then d_x(t) = 1. If J ≥ 0, the product in (11) is over all i, and r_i ≤ (J+m−1)/m < J/m + 1 ≤ (t+m)/(2m) + 1 = t/(2m) + 3/2, because c(x) ≥ 0 and c(y) ≤ m. As 1 − s ≤ e^{−s}, the product is at most exp(−Σκ^{r_i}) ≤ exp(−mκ^{t/(2m)+3/2}).

*Mixing time.* Let ε ∈ (0,1) and A = log(1/(1−ε)). By the upper bound d_n(t) ≤ ε as soon as t ≥ 2m(log(m/ε)/L + 3/2). So t_ε(n) ≤ 2m(log(m/ε)/L + 3/2) + 1. If d_n(t) ≤ ε, the lower bound gives mκ^{t/(2m)+3/2} ≤ A, i.e. t ≥ 2m(log(m/A)/L − 3/2). So |t_ε(n) − 2m log m/L| ≤ C′m with C′ = C′(κ,ε), and |n log n − m log m| ≤ 1 + log n ≤ 2n. ∎

**All rates.** The four cases listed in `target.md` are exhaustive and exclude each other. If both rates are 1 or both are 0, P is a permutation matrix. If exactly one is 1, the other is 0 (then a + b = 1) or lies in (0,1). If both are below 1 and not both 0, then either a + b = 1 or Theorem 2 applies.

## 9. Remarks

*Relation to the relaxation time.* Let 0 < |κ| < 1. By Theorem 3(i) the largest eigenvalue modulus below 1 is |κ|^{1/(2(n−1))}, with decay time t_rel = 2(n−1)/log(1/|κ|). If a, b < 1 (Theorem 2), the cutoff occurs at (½ + o(1))·log n·t_rel, as for n independent bits. If one rate is 1 (Theorem 4), it occurs at (1 + o(1))·log n·t_rel. So the relaxation time does not determine the cutoff time: the pairs (a,b) = (¾,¾) and (1,½) both have κ = ½, hence the same t_rel, but their cutoff times differ by a factor tending to 2. The reason is visible in (6) and (11). When both letters have positive equilibrium weight, m small biases of size κ^r are detected only through their sum of squares, which needs mκ^{2r} to be of order 1. When one letter has equilibrium weight 0, a single occurrence of it is decisive, which needs mκ^r to be of order 1. For |κ| = 1 there is no modulus below 1 and no such comparison.

*An example.* Let a = 1, b = ½. By (11), from the start with w = 1^m, ρ = 1 the chain is at the equilibrium state of its class at time t with probability Π_i(1 − 2^{−r_i}) if J ≥ 0, and with probability 0 if J < 0. At t = ⌊1.5·m log₂ m⌋ this probability tends to 0, in agreement with Theorem 4, although t is beyond the time m log₂ m that Theorem 2 gives for (¾,¾).

*Known results on the spectrum.* Prosen and Buča (*Exact matrix product decay modes of a boundary driven cellular automaton*, J. Phys. A (2017), arXiv:1705.06645) derived the leading decay modes for two families of stochastic boundaries in chains of even length, and conjectured the complete spectrum. For even n ≥ 4 and random bits the chain here is an extreme case of their conditional driving on N = n + 2 sites. At α = β = 1 − p and γ = δ = 0 the first site is reset to a fresh random bit and the last one to 1 in every period, and the n sites between them are swept in an alternating order. After one period the end sites have a fixed law and are independent of the rest, so the nonzero eigenvalues agree. A formal substitution in their equations for the leading modes gives λ^{2(n−1)} = κ or λ^{2(n−1)} = κ^{n−2}, and the first has the larger modulus for 0 < |κ| < 1. It does not show that their eigenvectors remain valid at these rates. So for even n ≥ 4 the value of the largest modulus in Theorem 3(i) is not counted as new in that case. It is proved here from Theorem 1, for all n and all a, b with 0 < |κ| < 1, because the comparison above uses it.

*Role of the right wall.* With right wall 0, (1) becomes u_{j+m} = v_j, and the return time is 1 + u_{j+1} + u_{j+m}. The sum of the return times no longer telescopes and depends on the whole history. So (4) and the product formula do not extend in this form.
