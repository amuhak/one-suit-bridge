# Referee report on `L6.md` (elementary proof of L6)

Classes: **fatal**, **gap**, **minor**, **verified**. Wästlund's Thms 8.1/9.1 are taken as given, and so is A0 (which is in any case classical; see §A0).

## Independent tests

I wrote my own code for these tests, not the authors' `l6.cpp`. It is `l6_check.py` in the session scratchpad, `…\scratchpad\rev\`, which is temporary.

- **A0.** Brute-force convolution of Catalan numbers matches k/(2j+k)·C(2j+k, j) for k ≤ 5 and j ≤ 6.
- **Lemma A, structure of W_d, Lemma B.** Checked by brute force over all (w, s) for n ≤ 7:
  - every fibre of (w, s) ↦ (ξ, h) has exactly D_h(ξ) elements, and the image is all of {(ξ, h) : D_h ≥ 1};
  - D_h(ξ) = d, and T_h(ξ) = A(w) − n − Y_s;
  - #{(w, s) : T_h ∈ [0, 2d−2]} = d·#E_d;
  - #{w ∈ W_d : U(w) = U} = Cat_d(U)·Cat_d(V);
  - both counts in Lemma B hold for every (d, U, y).
- **Thm B vs. full enumeration.** I computed D_𝐇 directly from the definitions for every deal with n ≤ 12. The two agree for every d, and the counts sum to C(2n, n), with exactly one deal having D_𝐇 = 0.
- **Thm B for large n.** Evaluated in log space, Thm B reproduces every entry of the Remark R table and the "exact" column of §7 at n = 10³, 10⁴ and 10⁵.
- **Thms A and C, and C2, against exact values** (exact Thm B in big integers):
  - Thm A, with ρ optimized, holds for n ∈ {8, 16, 64, 200, 400} and K ≤ 3.
  - Thm C holds for every d ≤ n/8 at n = 8, 16, 64, 200, 400.
    - At n = 400 its smallest ratio of bound to exact value is 57.2, at d = 1, as L6.md says.
    - For n ≤ 64 the e^{−n/8} term dominates, so the bound is valid but very loose there.
  - C2's expression times √n is 60.31 at n = 400. It decreases in n, so "≤ 61/√n for n ≥ 400" holds. The exact value of √n·E[1/(2D_𝐇−1); 𝐇<M] at n = 400 is 0.58.

## Section by section

**Notation, A_h = 2N_h. Verified.** Every edge is crossed up as often as down, so A_h = 2N_h and T_h = A_h − n + h.

**A0, the Catalan-forest formula. Verified, references real and appropriate.**
- The formula is the k-fold Catalan convolution [x^j] C(x)^k. Appending a down-step to each path, and applying the hitting-time theorem, gives the count (k/N)·C(N, j) with N = 2j + k. The edge case Cat_k(0) = 1 is right.
- Both references exist with the stated data:
  - Dvoretzky & Motzkin, *A problem of arrangements*, Duke Math. J. 14(2) (1947) 305–313, the source of the cycle lemma;
  - van der Hofstad & Keane, *An elementary proof of the hitting time theorem*, Amer. Math. Monthly 115(8) (2008) 753–756, which treats left-continuous walks and so covers ±1 steps.

  Both are appropriate.
- *Minor:*
  - Replace "I am confident both exist" with the confirmed citations.
  - A textbook pointer would also help, e.g. the Lagrange-inversion formula for C(x)^k. A0 needs no more than the one-paragraph cycle-lemma proof.

**A1. Verified.**
- (a) Termwise, (2j−1)²/(4j²) ≤ (2j−1)/(2j+1) and (2j−1)²/(4j²) ≥ (j−1)/j, and both products telescope.
- (b) In the even case the factor √2 is not even needed. In the odd case:
  - the ratio Π(1 − 2l/(m+1+l)) is right;
  - Σ 2l/(m+1+l) ≥ i(i+1)/(m+1+i) ≥ i(i+1)/N uses i ≤ m;
  - (2i+1)² − 1 = 4i(i+1);
  - e^{1/(4N)} < √2.
- (c) Here j = (N−k)/2 ≤ N/2 and N − 2j = k, so (c) follows from (b).
- (d) is as in limit.md, and |𝐇| ≤ H* = max(M, −m).

**Lemma A, the rotation-counting identity. Verified.**
- *d-to-1.* A preimage of (ξ, h) is determined by its s, and two conditions pin s down:
  - X_{−s} = h, because Y_0 = 0;
  - ξ_{1−s} = +1, because w_1 = +1.

  So the step at τ = 1 − s is an up-crossing of {h, h+1}. A closed walk has exactly as many up-crossings of an edge as down-crossings, namely D_h = d, so there are exactly d preimages, with distinct s. Conversely, every up-crossing yields a w with w_1 = +1, Y_0 = 0, n up-steps, and d down-crossings of {0, 1}.
- *Selecting 𝐇.* D_h ≥ 1 forces h ∈ [m, M−1]. Then T_h ∈ [0, 2d−2] ⇔ T_h ≥ 0 > T_{h+1} = T_h + 1 − 2d ⇔ h = 𝐇, by strict monotonicity on [m, M].
- *Cut pieces.* w starts by up-crossing {0, 1} and is closed, so its crossings of {0, 1} alternate up, down, …, up, down, d of each. It ends at 0 after the last down-crossing and its F-block.
  - Between an up-crossing and the next down-crossing the walk stays ≥ 1, so E_i is a lifted Dyck path, possibly empty.
  - Between a down-crossing and the next up-crossing (or the end) it stays ≤ 0, so F_i is a negated Dyck path.

  That gives d Dyck paths above and d below, in a bijective decomposition. A(w) = 2d + 2U, because the F-steps lie on edges ≤ −1.

**Thm A. Verified, including its range.**
- On E_d ∩ {|𝐇| ≤ ρ}: A − n ∈ [−𝐇, −𝐇 + 2d − 2], so |A − n| ≤ W_d.
- 2U takes even steps across a window of width 2W_d, so there are at most W_d + 1 values of U.
- N_U + N_V = 2n, N_U ≥ n − W_d − d and N_V ≥ n − W_d + d. Both are ≥ n − W − K > 0, which is exactly the hypothesis ρ + 3K < n + 2.
- The constants follow from Σ_{d≤K} d = K(K+1)/2 and C(2n, n) ≥ 4ⁿ/(2√n), and the asymptotic form with ρ = ⌈√(2n ln n)⌉ is right.
- *Minor:* the hypothesis n ≥ 2 is not used.

**Lemma B and Thm B. Verified.**
- The closed time intervals of the F_i are disjoint and cover {s : Y_s ≤ 0}, with time 0 identified with time 2n, the end of F_d. The same holds for the E_i and {Y_s ≥ 1}.
- A marked time at height y splits a Dyck path into 2y + 2 Dyck paths with total semilength reduced by y: cut at the last visits to levels 0, …, y−1 before the mark and at the first visits to levels y−1, …, 0 after it. Together with the other d − 1 paths this gives Cat_{d+1+2y}.

**Thm C (n ≥ 8, 1 ≤ d ≤ n/8). Verified.**
- *U ↔ V.* Swapping U and V maps the second window to t = A − n + y ∈ [1, 2d−1]. For fixed y, t has fixed parity, so Σ_U μ_y = d + (d−1) = 2d − 1.
- *Ranges of N_1 and N_2.*
  - N_1 + N_2 = 2n + 1.
  - N_1 ≥ n − y − d.
  - N_2 ≥ n + y − d + 2 and N_2 ≤ 2n, since N_1 ≥ d ≥ 1.
- *Bound on τ.* The Gaussian factor gives e^{−(d+1+2y)²/(4N_2)} ≤ e^{−y²/(2n)}, using N_2 ≤ 2n.
- *Branch y ≤ n/2.*
  - (21/64)^{−3/2} = 5.32.
  - Σ_y e^{−y²/2n} ≤ 1 + √(πn/2), and Σ 2y e^{−y²/2n} ≤ 2(n + √(n/e)) because the summand is unimodal.
  - The constant is 2√2 · 5.32 · 2 · 2 = 60.2.
  - The remainder is ≤ [0.627(d+1) + 0.607 + (d+1)√n/(2n)]/√n ≤ [0.804(d+1) + 0.607]/√n ≤ 0.81(d+2)/√n, using n ≥ 8.
- *Branch y > n/2.*
  - y ≤ V ≤ n − d, so d + 1 + 2y ≤ 2n, and at most n/2 values of y contribute.
  - The constant is 2√2 · 2n · (n/2) · 2√n = 5.66 n^{5/2}.
- "Below 10⁻⁵ of the first term for n ≥ 250" holds, just barely: the ratio is 9.8·10⁻⁶ at n = 250.

**Corollaries C1–C3. Verified.**
- **C1.**
  - Σ_{d≤K} d(2d−1) = K(K+1)(4K−1)/6 ≤ 7K³/6, since 3K² − 3K + 1 > 0.
  - The constants 70.3 and 6.61 are right.
  - The O(ε³) tail plus the cap √n/(2D_𝐇−1) ≤ √n give p-th moments for every p < 3, uniformly in n.
  - *Minor:* the "(exponentially small)" term is 6.61 ε³ n⁴ e^{−n/8}. It is not small until n ≳ 300; finite n are harmless, but say so.
- **C2.**
  - K = ⌊√n⌋ ≤ n/8 iff n ≥ 64.
  - 30.1 × 1.81 = 54.5, with 1 + 0.81(K+2)/√n ≤ 1.81(1 + 0.9/√n).
  - The tail is P(D > K)/(2K+1) ≤ 1/(2√n − 1).
  - Every term is decreasing in n for n ≥ 400, so the maximum is at n = 400, where it is 60.31 ≤ 61.
- **C3.**
  - limit.md's inequality |S̄_n + ½| ≤ 5E[1/(2D_𝐇−1); 𝐇<M] + 10.5δ_n + 1/C(2n,n) holds for every n; I verified it earlier.
  - Inserting C2 gives 305/√n + 10.5δ_n + 1/C(2n,n), and L4 makes δ_n ≤ (π/2)^{1/4} n^{−1/4}(1 + o(1)) explicit. So |S̄_n + ½| = O(n^{−1/4}) with explicit constants.
  - *Minor:* the bound drops below the trivial ½ only for n ≳ 3·10⁶; at n = 10⁶ it is 0.69. Say that this is an order bound, not a numerically useful one.

**§6, 𝐇 = H̲. Verified, with one minor gap.**
- The case analysis is correct:
  - for |k| < n, T_k = k − n < 0 when k > M and T_k = n + k > 0 when k < m;
  - generic case: the largest k with T_k ≥ 0 lies in [m, M] and equals 𝐇;
  - M = n ⇔ West holds the top n cards, with T_n = 0;
  - m = −n gives T_{−n} = 0 and T_{−n+1} = −1, so 𝐇 = −n.
- *Minor gap:* §6 takes "the largest k ∈ (−n, n) with T_k ≥ 0" as Wästlund's H̲ *because the code scans that way*. The paper (p. 8) defines H̲ instead as the zero index, or the k with T_k > 0 > T_{k+1}. One sentence closes this: by the facts above and strict monotonicity on [m, M], T on (−n, n) has exactly one sign change, so the paper's H̲ is the largest k with T_k ≥ 0. The proof should cite the paper's definition, not the code.

**Remark R. Correctly labelled numerics only.** My values match: 1.1612, 6.9429 and 17.262 at n = 10³, and 1.1317, 6.7901 and 16.974 at n = 10⁵. The limit (4/√π) d(d−½) agrees with the χ₃ density at scale √(n/2), since (4/√π)d² n^{−3/2} is that density at d.

**§7 and §8.** The tables agree with my values where I recomputed them. Two editorial problems:
- *Minor:* L6.md cites "review points 1, 2, 4, 5", but my report on limit.md is not numbered, so the references are ambiguous. Name the issues instead (bridge F2, step-1 conditioning, citation route, 𝐇 = H̲).
- *Minor:* limit.md itself has not been updated. Its Status table, the Theorem header ("D_𝐇 → ∞ by L6") and §7 still describe L6 as an invariance-principle sketch. §7 should be replaced by, or point to, L6.md's Thm A, and C1's item (i) should be marked as proved (Cor C1).

## Verdict

**Yes.** Given Wästlund's Thms 8.1/9.1 and the classical formula A0, limit.md (L0–L5, §8) together with L6.md (Lemma A, Thm A) fully establishes S̄_n → −½.

Thm A proves P(D_𝐇 ≤ K) → 0 for each fixed K, which is the only form §8 needs. The proof is elementary, and I checked every inequality in it by hand and numerically. Cor C3 also gives |S̄_n + ½| = O(n^{−1/4}) with explicit constants, valid for n ≥ 400.

Nothing fatal and no real gaps remain. The leftover items are presentation:
- A0's citations should be stated firmly; they are real.
- §6 should cite the paper's definition of H̲ rather than the code.
- limit.md's Status table and §7 must be updated to point to L6.md.
- The minor points from my report on limit.md still stand: the "; 𝐇 < M" restriction in the table, the self-references to "the task", the fit uncertainty, and so on.

Still unproved, and needed by neither result: the χ₃ limit law, and conjectures C1/C2 (the constant 1/(2√π)). L6.md's Cor C1 removes one of C1's two obstacles (uniform integrability). The other, showing the generic and exception-net terms are o(n^{−1/2}), remains open.
