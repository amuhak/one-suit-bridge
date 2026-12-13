# Two-person single-suit whist: the average score tends to −1/2

Prior work: Wästlund proved S̄_n → −1/2 with error O(n^{−1/5}) (*A solution of two-person single-suit whist*, preprint, Linköping Studies in Mathematics No. 3, 2005, Theorem 11.12; not in the EJC version). The argument below is independent and gives O(n^{−1/4}).

**Theorem.** S̄_n → −1/2. More precisely, for every n,

  |S̄_n + 1/2| ≤ 5·E[1/(2D_𝐇 − 1); 𝐇 < M] + 10.5·δ_n + 1/C(2n,n),  with δ_n ≤ (π/2)^{1/4} n^{−1/4} (1 + o(1)),

where D_𝐇 is the local time of the deal's random-walk bridge at its "median level" 𝐇 (defined in §2), and D_𝐇 → ∞ in probability (L6.md). L6.md's Corollary C3 makes this |S̄_n + ½| = O(n^{−1/4}).

**Status.**

| Step | Content | Status |
|---|---|---|
| L0 | S̄_n = −P_n | rigorous; Lean (`dealSum_eq_neg_count_oddH'`) |
| L1 | bridge encoding T_k = 2N_k − n + k; Lemma 5.2 | rigorous; Lean (`T_eq_Tp`, `Tp_strictAnti`) |
| L2 | where Thm 9.1 deviates from the generic rule; decomposition (★) | rigorous; Lean (`dealSum_decomposition'`) |
| L3 | rotation identity | rigorous; Lean (`Limit/Rot`, `Limit/Generic`) |
| L4 | generic term ≤ δ_n/2 = O(n^{−1/4}) | rigorous; Lean proves δ_n → 0 (`gen_bound`, `Q_le`), not the rate |
| L5 | P(zero case or exception) ≤ 5E[1/(2D_𝐇−1)] + 10δ_n + 1/C(2n,n) | rigorous; Lean in the form P(NZ) ≤ P(D_𝐇 ≤ K) + 5/(2K+1) + 10δ_n (`nz_bound`) |
| L6 | D_𝐇 → ∞ in probability | rigorous; proof in `L6.md`; Lean (`lemmaA`, `split_bound`, `cycle_bound`) |
| Thm | S̄_n → −1/2 | rigorous; Lean (`Whist.Limit.limit_half`) |
| C1 | 1/2 − P_n = 1/(2√(π n)) + O(1/n), i.e. c = 1/(2√π) ≈ 0.28209 | **conjecture** (heuristic + numerics: 0.2815 ± 0.0008 from the total, 0.28215 from the dominant term) |
| C2 | 1/2 − P_n = c/√n + (α + (−1)^{n+1}β)/n + …, with α ≈ 0.20, β ≈ 0.10; the generic term alone is (−1)^{n+1}/(4n) | **conjecture** (numerics) |

Everything uses Wästlund's Theorems 8.1 and 9.1 in the form stated in the task; both are now proved in Lean for every deal (`lean/Whist/W91/`). I checked them against a full minimax solver for **both** leads on every deal with n ≤ 10 (`check_small.py`: 0 mismatches). Lemma 5.2 and the parity of T_k are reproved in L1, so they are not assumed.

## 0. Notation

Ranks 0..2n−1. West = leader, East = follower. Read the ranks upward and step ξ_r = +1 if rank r−1 is East's, −1 if West's; X_0 = 0, X_r = ξ_1 + … + ξ_r. A uniform deal is a uniform bridge X of length 2n (X_{2n} = 0).

- d_i = level after the i-th down-step = e_i − i, where e_i = #{East cards below W_i}.
- D_c = #{i : d_i = c} (down-steps ending at c; equivalently down-crossings of the edge {c, c+1}); N_k = Σ_{c ≥ k} D_c.
- L_c = #{1 ≤ r ≤ 2n : X_r = c} = D_c + U_c, where U_c = #{up-steps ending at c}. Since the path is closed, every edge is crossed up and down equally often, so **U_c = D_{c−1}**.
- m = min X, M = max X, R = M − m ≤ n.
- a = 1[West holds the top card] = 1[ξ_{2n} = −1].
- P_n = P(n + H odd), H = Wästlund's H.

## 1. L0 — exact reduction (rigorous given Thm 8.1)

By Thm 8.1, West's score on lead is H − 1[n+H odd], and East's score when East leads is −H − 1[n+H odd]. Swapping hands is a bijection on deals that turns "East leads" into "West leads", so both scores have average S̄_n. Adding: 2S̄_n = −2P_n. ∎ (Exact check: S̄_n = −P_n for n ≤ 10 against minimax, and the fractions in the task.)

## 2. L1 — bridge encoding (rigorous)

**Lemma 1.** For |k| < n, T_k = 2N_k − n + k.

*Proof.* A_{i,i+k} = +1 iff i + k ≤ e_i iff d_i ≥ k. For k ≥ 0 the diagonal is i = 1..n−k, and i > n−k forces d_i ≤ n − i < k, so T_k = 2N_k − (n−k). For k < 0 the diagonal is i = 1−k..n, and i ≤ −k forces d_i ≥ −i ≥ k, so T_k = 2(N_k + k) − (n + k) = 2N_k − n + k. ∎

Define T_k = 2N_k − n + k for every integer k. Then:

- T_k ≡ n + k (mod 2).
- T_k = n + k for k ≤ m, and T_k = k − n for k ≥ M.
- On [m, M], T is **strictly decreasing**: T_{k+1} − T_k = 1 − 2D_k ≤ −1, because every edge between m and M is crossed, hence down-crossed (D_k ≥ 1 for m ≤ k < M).
- T_m = n + m ≥ M ≥ 0 and T_M = M − n ≤ m ≤ 0 (both use R ≤ n).

So T changes sign exactly once and has at most one zero (Wästlund's Lemma 5.2). Define the **median level**

  𝐇 = max{k ∈ [m, M] : T_k ≥ 0}.

𝐇 equals Wästlund's H̲ in all cases: the sign-change index, the zero index when some T_k = 0, and ±n when one hand holds the n top cards (verified on every deal, n ≤ 17, and on all Monte Carlo deals). Since T_k/(2n) ≈ (fraction of time above k) − 1/2, 𝐇 is the level that splits the bridge's occupation time in half.

Let **Z** = {T_k = 0 for some k ∈ [m, M]}. This includes the two deals where one hand holds the n top cards (T_{±n} = 0); off those two deals Z is Wästlund's "T_k = 0" case. Hand swap maps X → −X and T_k → −T_{−k}, preserves Z and exchanges the ace, so **P(Z, a = 1) = P(Z)/2 exactly.**

## 3. L2 — where Thm 9.1 matters (rigorous given Thm 9.1)

Call a deal *generic* if it is in neither Z nor Exc, where Exc is the set of non-Z deals on which Thm 9.1's exceptional branch fires (East ace and H = H̄, or West ace and H = H̲).

**Lemma 2.**
1. Generic: H = 𝐇 + a.
2. Z: H = 𝐇 and n + H is even.
3. Exc with East ace ⇒ T_{𝐇+1} ∈ {−1, −2}; Exc with West ace ⇒ T_𝐇 ∈ {1, 2}.

*Proof.* (1) and (2) are Thm 9.1 plus T_𝐇 = 0 ⇒ 𝐇 ≡ n. For (3), East ace: condition (1) gives H̄ ≥ 0, so T_{H̄} = Σ_{i=1}^{n−H̄} A_{i,i+H̄} equals the sum in condition (2) plus A_{1,1+H̄} + A_{n−H̄,n}. The last entry is −1 because East holds E_n, the ace. So T_{H̄} ≥ 0 + (−1) + (−1), while T_{H̄} < 0 off Z. West ace is symmetric: A_{n,·} = +1 gives T_{H̲} ≤ 2. (If n − H̄ = 1 the diagonal has one entry, A_{1,n} = −1, and the claim still holds.) ∎

Condition (3) of Thm 9.1 is never used. Numerically, no exception ever occurred off these near-zero values (exact n ≤ 17; all Monte Carlo deals).

Write gc = 1[n + 𝐇 + a odd] (the generic cost). On Z, gc = a by (2), and an exception flips the parity of n + H. Hence, per deal,

  1[n+H odd] = gc − 1[Z, a=1] − 1[Exc, gc=1] + 1[Exc, gc=0],

and taking expectations (gc = (1 − (−1)^{n+𝐇+a})/2):

  **(★)  1/2 − P_n = ½E[(−1)^{n+𝐇+a}] + P(Z, a=1) + (P(Exc, gc=1) − P(Exc, gc=0)).**

Call the three terms *generic*, *zero*, and *exception net*. (★) holds exactly for every n (checked with rationals for n ≤ 10, and by integer counts for n ≤ 17).

## 4. L3 — rotation identity (rigorous)

For 1 ≤ r ≤ 2n let ρ_r ξ = (ξ_{r+1}, …, ξ_{2n}, ξ_1, …, ξ_r). Each ρ_r is a bijection on deals, so E F = E[(1/2n) Σ_r F(ρ_r ξ)] for every function F of the deal.

Let c = X_r and Y = ρ_r ξ. Then Y_s = X_{r+s} − c (indices mod 2n), D^Y_k = D_{k+c}, [m_Y, M_Y] = [m, M] − c, and **T^Y_k = T_{k+c} − c**. So

  𝐇(Y) = G(c) − c,  G(c) := max{j ∈ [m, M] : T_j ≥ c}  (nonempty, since T_m ≥ M ≥ c),
  a(Y) = 1[ξ_r = −1],  V(c) := T^Y_{𝐇(Y)} = T_{G(c)} − c ≥ 0,  n + 𝐇(Y) ≡ V(c) (mod 2).

As c increases, V(c) is a sawtooth. On the *tooth* I_j = (T_{j+1}, T_j] ∩ ℤ, which has length 2D_j − 1, G ≡ j and V runs from 2D_j − 2 down to 0. Y ∈ Z iff V(c) = 0. Grouping the rotations by level c, and using U_c = D_{c−1}:

  (3a) E(−1)^{n+𝐇+a} = E[(1/2n) Σ_c (−1)^{V(c)} (D_{c−1} − D_c)]
  (3b) P(Z) = E[(1/2n) Σ_{c: V(c)=0} L_c],  P(Z, a=1) = E[(1/2n) Σ_{c: V(c)=0} D_c]
  (3c) E φ(D_𝐇) = E[(1/2n) Σ_c L_c φ(D_{G(c)})]

These hold exactly (checked with rationals for n ≤ 10, and to floating point for n ≤ 17). They also give a variance-reduced Monte Carlo estimator (§9).

## 5. L4 — the generic term is O(n^{−1/4}) (rigorous)

Let δ_n = (1/2n) E Σ_c |D_{c−1} − D_c|. By (3a), **|½E(−1)^{n+𝐇+a}| ≤ δ_n/2**. This settles the task's heuristic (c), parity equidistribution jointly with the ace, without a local limit theorem.

**Lemma 4.** E|D_{c−1} − D_c| ≤ E[1(L_c ≥ 1)(1 + √L_c)] for every level c.

*Proof.* D_{c−1} − D_c = U_c − D_c = Σ_{i=1}^{L_c} s_i, where s_i = ±1 is the direction of the step into the i-th visit to c. For i ≥ 2, the path between visits i−1 and i is an excursion strictly above or strictly below c, and s_i is minus its side. Reflecting that one excursion about c is an involution on deals: it preserves the number of West cards, the visit times, and every other excursion. The group (ℤ/2)^{L_c−1} therefore acts freely. On each orbit, s_2, …, s_{L_c} are i.i.d. fair signs while s_1 and L_c are fixed. So E[|Σ s_i| | orbit] ≤ 1 + √(L_c − 1). ∎

**Lemma 4′.** E R ≤ √(2πn).

*Proof.* By the reflection principle, P(M ≥ h) = C(2n, n+h)/C(2n, n) = Π_{j=1}^{h} (n−j+1)/(n+j) ≤ exp(−h²/(2n)). So E M ≤ ∫_0^∞ e^{−x²/2n} dx = √(πn/2), and −m has the same law as M. ∎

Only levels in [m, M+1] contribute, and Σ L_c = 2n. Cauchy–Schwarz and Jensen give

  δ_n ≤ (1/2n)[E R + 2 + √(2n(E R + 2))] = (π/2)^{1/4} n^{−1/4} + O(n^{−1/2}).

Measured: n^{1/4} δ_n ≈ 0.70 at n = 10³–10⁴ (§9), so the order n^{−1/4} is the true size of δ_n. The generic term itself is far smaller, O(1/n), because of cancellation within each tooth (§9).

## 6. L5 — zero cases and exceptions (rigorous)

Let NZ = {∃k ∈ [m, M] : |T_k| ≤ 2}. By Lemma 2, Z ∪ Exc ⊂ NZ.

Rotate to level c ∈ I_j with j < M. Since T is strictly decreasing, Y ∈ NZ iff V(c) ∈ {0, 1, 2} or V(c) ≥ 2D_j − 3, which is at most 5 values of c per tooth. On a tooth, max L ≤ (mean of L over the tooth) + (total variation of L over the tooth), with L extended by 0 outside [m, M]. Summing over teeth and applying (3c) with φ(D) = 1/(2D − 1):

  P(Z) + P(Exc) ≤ P(NZ) ≤ 5E[1/(2D_𝐇 − 1); 𝐇 < M] + (5/2n) E Σ_c |L_c − L_{c−1}| + 1/C(2n,n).

The last term is the single deal G(c) = M (West holds the n top cards). Since L_c − L_{c−1} = D_c − D_{c−2}, the middle term is ≤ 10δ_n. ∎

## 7. L6 — local time at the median level diverges

**Superseded.** `L6.md` Theorem A proves P(D_𝐇 ≤ K) → 0 elementarily, which is all §8 uses. The sketch below is kept only for the χ₃ limit law, which is not needed.

**Lemma 6.** D_𝐇/√(n/2) converges in law to ℓ^q, the occupation density of a standard Brownian bridge b at the level q that splits its time in half. Since ℓ^q > 0 a.s., D_𝐇 → ∞ in probability.

*Proof sketch.* Ingredients assumed, not reproved:

- **(F1)** b has a jointly continuous occupation density ℓ^x with ℓ^x > 0 for all x ∈ (min b, max b), a.s. (Ray–Knight; or by the Vervaat transform from the excursion case.)
- **(F2)** The invariance principle for simple-random-walk local times: (X_{⌊2nt⌋}/√(2n), L_{⌊x√(2n)⌋}/√(2n)) → (b_t, ℓ^x) in law, jointly and uniformly in t and x. For the free walk this is Knight (1963) / Borodin (1981) / Révész (1981). The bridge version follows by absolute continuity on [0, (1−η)2n] (local CLT) plus time reversal.

Given F1 and F2:

1. By Hoeffding applied to the excursion signs of Lemma 4, on {max L ≤ K√n} we have max_c |D_c − D_{c−1}| ≤ n^{0.4} with probability 1 − o(1). So D_c = L_c/2 + o(√n) uniformly in c.
2. N_k = ½#{r : X_r ≥ k} − ½D_{k−1}. So T_{⌊x√(2n)⌋}/(2n) → A(x) − ½ uniformly, where A(x) = ∫_0^1 1(b_t ≥ x) dt.
3. A is continuous and, by F1, strictly decreasing on [min b, max b]. So A(q) = ½ has a unique root, and monotonicity of T on [m, M] gives 𝐇/√(2n) → q in probability.
4. Steps 1 and 3, plus equicontinuity of ℓ, give D_𝐇/√(2n) → ℓ^q/2. ∎

**Identification of the limit (cited; numerically confirmed).** By the Vervaat transform, b's occupation measure is a translate of that of the normalized excursion e. Jeulin's theorem says (ℓ^{F^{−1}(t)})_t has the law of (2e_t)_t, where F is the occupation distribution function. Since e_{1/2} has the law of ½χ₃, **ℓ^q has the law of χ₃** (density √(2/π) x² e^{−x²/2}). Measured D_𝐇/√(n/2) moments are in §9.

## 8. Proof of the Theorem, and the constant

By (★), L4 and L5, using that Z and Exc are disjoint subsets of NZ:

  |S̄_n + ½| = |½ − P_n| ≤ δ_n/2 + P(NZ) ≤ 5E[1/(2D_𝐇−1); 𝐇 < M] + 10.5δ_n + 1/C(2n,n).

Here 1/(2D_𝐇 − 1) ≤ 1 and → 0 in probability by L6, so the expectation → 0 by bounded convergence, and δ_n → 0 by L4. ∎

**Conjecture C1: c = 1/(2√π).** Heuristic: within a tooth of length 2D − 1, if L_c is locally constant and the ace is independent of V, then:

- The generic rule costs a trick on exactly half of the rotations: West ace costs when V is even (D values), East ace when V is odd (D − 1 values), out of 2(2D − 1).
- The zero case removes one West-ace cost per tooth.
- Exceptions cancel in pairs (V = 2D−2 vs 2D−3 for East, V = 1 vs 2 for West).

So 1/2 − P_n ≈ E[1/(2(2D_𝐇 − 1))] ≈ E[1/(2√(2n)·χ₃)] = **1/(2√(πn))**, using E[1/χ₃] = √(2/π). Equivalently P(Z) ≈ 1/√(πn) ≈ 0.5642/√n.

Making this rigorous needs (i) uniform integrability of √n/D_𝐇, i.e. P(D_𝐇 ≤ ε√n) = O(ε^{1+η}), now proved (`L6.md` Corollary C1), and (ii) control of the generic and exception-net terms at order o(n^{−1/2}), i.e. beyond the crude TV bound, which is still open.

## 9. Numerical evidence

Sources: `data/exact.txt` enumerates all deals for n ≤ 17. `data/sample.txt` is Monte Carlo, with M = 1.6·10¹⁰/n deals (3.2·10⁸ at n = 50, 1.6·10⁶ at n = 10⁴). Statistics marked "rot" are the rotation averages (3a)–(3c), i.e. exact conditional expectations given the deal's cyclic class, so their standard errors are far smaller than the plain indicator SEs.

**Structural checks (L1, L2).** These held on every enumerated deal for n ≤ 17 (≈ 3.1·10⁹ deals) and on every Monte Carlo deal:

- 𝐇 equals the H̲ computed by Wästlund's T_k scan;
- every Thm 9.1 exception has |T| ∈ {1, 2} at the diagonal Lemma 2 predicts;
- (★) holds term by term;
- the rotation averages match the plain averages exactly (n ≤ 17).

**Decomposition (★), all terms × √n.** "Total" is 1/2 − P_n from the reduced estimator: generic and zero by rotation, exception net plain. The ± is its SE.

| n | total | generic | zero = P(Z,a=1) | exc. net | P(Z) | P(Exc) | E[1/(2D_𝐇−1)] | n^{1/4} δ_n |
|---|---|---|---|---|---|---|---|---|
| 16 (exact) | 0.3192 | −0.0638 | 0.3296 | +0.0534 | 0.659 | 0.243 | 0.675 | — |
| 17 (exact) | 0.3776 | +0.0609 | 0.3281 | −0.0114 | 0.656 | 0.247 | 0.671 | 0.725 |
| 50 | 0.3011 ± 0.0001 | −0.0357 | 0.3079 | +0.0289 | 0.616 | 0.361 | 0.620 | 0.710 |
| 51 | 0.3298 ± 0.0001 | +0.0352 | 0.3077 | −0.0130 | | | | |
| 200 | 0.2908 ± 0.0003 | −0.0177 | 0.2948 | +0.0137 | 0.590 | 0.455 | 0.591 | 0.701 |
| 201 | 0.3037 ± 0.0003 | +0.0177 | 0.2948 | −0.0088 | | | | |
| 1000 | 0.2852 ± 0.0010 | −0.0080 | 0.2877 | +0.0056 | 0.575 | 0.515 | 0.576 | 0.695 |
| 1001 | 0.2896 ± 0.0010 | +0.0080 | 0.2876 | −0.0060 | | | | |
| 10000 | 0.277 ± 0.006 | −0.0023 | 0.2841 | −0.005 ± 0.006 | 0.568 | 0.546 | 0.568 | 0.693 |
| conj. ∞ | 1/(2√π) = 0.28209 | 0 | 0.28209 | 0 | 1/√π = 0.5642 | ? | 0.5642 | — |

Readings:

- **L4.** δ_n ~ 0.69 n^{−1/4}, below the proved (π/2)^{1/4} ≈ 1.12. The generic term is much smaller than this bound: n·(generic)·(−1)^{n+1} = 0.258, 0.251, 0.252, 0.251, 0.250, 0.253 at n = 10, 17, 50, 101, 200, 1000. So generic = (−1)^{n+1}/(4n)(1 + o(1)). This term is the main source of the even/odd alternation.
- **L5.** P(Z) and P(Exc) both decay like n^{−1/2}. P(Z) ≈ E[1/(2D_𝐇−1)], exactly as the sawtooth picture predicts. P(Exc)·√n is still rising (0.36 → 0.55) and plausibly tends to the same 1/√π. Your runs at n = 10⁵ give P(Z)·√n = 0.58 and P(Exc)·√n = 0.59 (SE ≈ 0.013).
- **L6.** D_𝐇/√(n/2) vs χ₃ (E 1/x = 0.7979, E x = 1.5958, E x² = 3):

  | n | E 1/x | E x | E x² |
  |---|---|---|---|
  | 50 | 0.774 | 1.600 | 2.980 |
  | 200 | 0.785 | 1.601 | 3.007 |
  | 1000 | 0.791 | 1.599 | 3.008 |
  | 10000 | 0.796 | 1.597 | 3.003 |

**The constant c.**

- Zero term alone: a fit of √n·P(Z,a=1) = c + κ/√n + κ′/n over n ≥ 30 gives c = **0.28215**, κ = 0.174 (statistical error < 10⁻⁴, model error dominates).
- Total, weighted least squares over n = 50..10⁴ of (1/2 − P_n)√n = c + (α + (−1)^{n+1}β)/√n + γ/n: c = **0.2815 ± 0.0008**, α = 0.20 ± 0.02, β = 0.102 ± 0.001, γ = 0.30 ± 0.08 (χ²/dof = 47/11). Without γ: c = 0.2787 ± 0.0003, but χ²/dof = 62/12, so that model is too rigid.
- Both agree with 1/(2√π) = 0.28209.

**Even/odd.** The 1/n coefficient of 1/2 − P_n is about α − β ≈ 0.10 for even n and α + β ≈ 0.30 for odd n. Its parts:

- zero term: +0.17 for both parities;
- generic term: −0.25 (even), +0.25 (odd);
- exception net: about +0.18 (even), about −0.12 (odd, still drifting; n·excnet = −0.11, −0.12, −0.15, −0.19 at n = 101, 201, 501, 1001).

So the alternation of S̄_n is an O(1/n) effect: (1/2 − P_n)√n differs between n and n+1 by ≈ 0.2/√n.

## Files

- `check_small.py`: exact checks for n ≤ 10. Covers minimax vs Thm 8.1/9.1 for both leads, S̄ = −P, 𝐇 = H̲, exceptions near zero, rotation identities, and (★) in rationals.
- `mc.cpp` → `mc.exe exact n` / `mc.exe sample n M seed`: all statistics above, using the reference solver logic from `../enumerate/whist.cpp`.
- `fit.py`: the fits in §9.
- `runs.sh`: reproduces `data/exact.txt` (n ≤ 17, all deals) and `data/sample.txt` (Monte Carlo). Uses 8 threads; each run takes under a minute.
