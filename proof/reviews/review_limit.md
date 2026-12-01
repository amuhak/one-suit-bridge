# Referee report on `limit.md` ("the average score tends to −1/2")

Scope: L0–L6, the Theorem (§8) and conjectures C1–C2. Wästlund's Theorems 8.1 and 9.1 are taken as given. Classes: **fatal**, **gap**, **minor**, **verified**.

## Independent numerical tests

I wrote my own code for these tests, separate from the authors'. The scripts are in the session scratchpad, `…\scratchpad\rev\`, which is temporary.

- `minimax_check.py` has its own minimax solver and its own implementation of Thm 9.1, transcribed from the PDF images with the bars read correctly. For every deal with n ≤ 10, both leads match Thm 8.1/9.1 with 0 mismatches. S̄_n with West leading = S̄_n with East leading = −P_n, e.g. S̄_10 = −964/2431.
- `struct_check.py` covers every deal with n ≤ 12, in exact rationals or integers. It checks:
  - Lemma 1 on all diagonals;
  - the facts in L1;
  - 𝐇 = H̲;
  - Z = (Wästlund zero ∪ extremes);
  - Lemma 2 (1)–(3);
  - the per-deal identity behind (★), and (★) itself;
  - P(Z, a=1) = P(Z)/2;
  - (3a), (3b) and (3c), plus the same identity for NZ and for {𝐇 = M}, as exact equalities of totals;
  - Lemma 4 for every level c;
  - Lemma 4′;
  - the δ_n bound;
  - the L5 inequality for every deal, in its rotation-sum form;
  - the final inequality.

  Everything holds. The values agree with `data/exact.txt` to every printed digit for n ≤ 12.
- `pointwise.py` covers all 268,284 (deal, rotation) pairs for n ≤ 8. For each pair it checks T^Y_k = T_{k+c} − c, 𝐇(Y) = G(c) − c, a(Y), V(c), D^Y_{𝐇(Y)} = D_{G(c)}, and the L5 rule "Y ∈ NZ iff V ∈ {0,1,2} or V ≥ 2D_j − 3". It also checks the hand-swap rule T′_k = −T_{−k}. All pass.
- Lemma 4 holds in a sharper form, as an exact equality for n ≤ 12: E|D_{c−1} − D_c| = E f(L_c), where f(L) = E|1 + (sum of L−1 fair signs)|. This confirms the orbit/i.i.d. claim exactly.

## Wästlund's theorems as used

I checked them against the PDF images on pp. 8 and 16–17.

- **Thm 8.1.** West takes (n+H)/2 tricks, rounded down if West leads and up if East leads, with H ∈ {H̲, H̄}. L0's translation is correct: the leader's score is H − 1[n+H odd] when West leads and −H − 1[n+H odd] when East leads.
- **Thm 9.1.** On the East-ace branch:
  - condition 2 uses H̄;
  - condition 3's first sum uses A_{i,i+H̲} and its second sum uses A_{i,i+H̄}.

  On the West-ace branch:
  - condition 2 uses H̲;
  - condition 3's first sum uses A_{i−H̄,i} and its second sum uses A_{i−H̲,i}.

  `wastlund.py` and `mc.cpp` follow this exactly. L2 uses only conditions 1–2, with the right bars, and it defines Exc correctly: East ace and H = H̄, or West ace and H = H̲.
- **Minor.** `limit.md` never states either theorem. It points to "the form stated in the task". A self-contained write-up should quote Thm 8.1 and conditions 1–2 of Thm 9.1.

## Lemma by lemma

**L0: S̄_n = −P_n. Verified.** Hand swap is a bijection that maps "East leads on deal w" to "West leads on the complement deal". So the average of the East-lead scores is also S̄_n, and adding the two formulas from Thm 8.1 gives the claim. Exact for n ≤ 10.

**L1: T_k = 2N_k − n + k; monotonicity; 𝐇. Verified, with one minor gap.**
- d_i ≥ k ⇔ A_{i,i+k} = +1. The two ranges are right:
  - k ≥ 0: i = 1..n−k; rows with i > n−k are off the diagonal and have d_i < k, so they add nothing to N_k.
  - k < 0: i = 1−k..n; the −k rows with i ≤ −k all have d_i ≥ k.
- The extension outside [m, M] is correct. T_{k+1} − T_k = 1 − 2D_k ≤ −1 holds on [m, M), where D_k ≥ 1.
- R ≤ n because a closed path of length 2n that visits both m and M has length at least 2R.
- *Minor gap.* "𝐇 = H̲ in all cases" is supported only by computation. It has a two-line proof that should be given. For |k| < n, the extended T equals n + k > 0 for k < m and k − n < 0 for k > M. So Wästlund's sign change, his zero, and the extremes T_{±n} = 0 all lie in [m, M], where T is strictly decreasing.
- Hand swap gives D′_c = D_{−c−1}, so T′_k = −T_{−k}. It also exchanges the ace and preserves Z, so P(Z, a=1) = P(Z)/2. Verified.

**L2: Lemma 2 and (★). Verified.**
- (1)–(2) restate Thm 9.1 together with T_𝐇 = 0 ⇒ 𝐇 ≡ n.
- (3), East ace: H̄ ≥ 0 and H̄ ≤ n−1, because T_{H̄} < 0 rules out H̄ = n. Then T_{H̄} = A_{1,1+H̄} + (condition-2 sum) + A_{n−H̄,n} ≥ −1 + 0 − 1, using A_{n−H̄,n} = −1 since E_n is the ace. The edge cases n − H̄ ∈ {1, 2} also work.
- (3), West ace: T_{H̲} = A_{1−H̲,1} + (condition-2 sum) + A_{n,n+H̲} ≤ 2.
- In the per-deal identity, Exc flips the parity relative to the generic rule, and on Z we have gc = a. Taking expectations gives (★) exactly.

**L3: rotation identities. Verified.**
- ρ_r preserves the number of West cards, so it is a bijection on deals; averaging over r ∈ 1..2n is legitimate.
- Y_s = X_{r+s} − c, D^Y_k = D_{k+c}, N^Y_k = N_{k+c} and T^Y_k = T_{k+c} − c.
- G(c) is well defined because T_m = n + m ≥ M ≥ c.
- Tooth I_j has 2D_j − 1 points, with V running from 2D_j − 2 down to 0. Grouping the r by X_r = c and using U_c = D_{c−1} gives (3a)–(3c).
- All of this was also checked pointwise.

**L4: |generic| ≤ δ_n/2 and δ_n = O(n^{−1/4}). Verified.**
- *Lemma 4.* Reflecting one inter-visit excursion about c preserves the step counts, the visit times and the other excursions. It is an involution and flips exactly one s_i. *Minor:* "the group (ℤ/2)^{L_c−1} acts" is loose, because the group depends on the deal. Better: deals split into classes of size 2^{L_c−1} on which s_2…s_L are uniform.
- *Lemma 4′.* P(M ≥ h) = C(2n, n+h)/C(2n, n) is correct. *Minor:* the bound Π ≤ e^{−h²/2n} is stated without proof. It holds for h ≤ n via log Π ≤ −Σ(2j−1)/(n+j) ≤ −h²/(n+h). For h > n, P(M ≥ h) = 0.
- *δ_n bound.* Cauchy–Schwarz and Jensen are applied correctly, and the constant (π/2)^{1/4} checks out. *Minor:* the contributing levels are [m, M], not [m, M+1], but the looser range is harmless.

**L5: P(NZ) ≤ 5E[1/(2D_𝐇−1); 𝐇<M] + 10δ_n + 1/C(2n,n). Verified.**
- Since T^Y is strictly decreasing, |T^Y| ≤ 2 somewhere iff T^Y_{𝐇(Y)} ≤ 2 or T^Y_{𝐇(Y)+1} ≥ −2. On tooth j < M this means V ∈ {0, 1, 2, 2D_j−3, 2D_j−2}, at most 5 values.
- "max ≤ mean + TV" holds on each tooth, with L = 0 outside [m, M].
- The teeth are disjoint, so the TV terms sum to at most Σ_c |L_c − L_{c−1}|, and L_c − L_{c−1} = D_c − D_{c−2} gives the factor 10δ_n.
- The tooth for j = M occurs only when c = m = T_M, i.e. R = n. It contributes exactly P(𝐇 = M) = 1/C(2n,n).
- *Minor:* the Status table drops the restriction "; 𝐇 < M". Without it, 1/(2D_𝐇 − 1) = −1 on the deal with 𝐇 = M, where D_M = 0.

**§8: combination. Verified, conditional on L6.**
- (★) gives |½ − P_n| ≤ δ_n/2 + P(Z, a=1) + P(Exc) ≤ δ_n/2 + P(NZ), and L4/L5 give the stated bound.
- On {𝐇 < M}, 1/(2D_𝐇 − 1) ≤ 1, so bounded convergence needs only P(D_𝐇 ≤ K, 𝐇 < M) → 0 for each fixed K.
- *Minor:* the "more precisely" bound is not effective, because E[1/(2D_𝐇−1)] has no proven rate.
  - Using the measured δ_n ≈ 0.69 n^{−1/4}, it falls below the trivial bound ½ only for n ≳ 5·10⁴.
  - Using the proven bound on δ_n, it needs n ≳ 3·10⁵.

  The result is a limit theorem only.

**L6: D_𝐇 → ∞ in probability. Gap.** This is the main issue.
- §7 is explicitly a "proof sketch", yet the Status table calls it "rigorous modulo the invariance principle". The sketch's logic is sound: steps 2–4 follow from F1 and F2 by Skorokhod coupling.
- F2, however, is not available in the form used. F2 claims a joint invariance principle for the SRW *bridge* together with its local times, uniform in x. The cited results (Knight, Borodin, Révész) are for the free walk. The one-line transfer "absolute continuity on [0, (1−η)2n] plus time reversal" leaves out the step of gluing the two halves. That step needs a local-limit argument conditioned on the halves meeting, or a precise citation.
- Step 1 is slightly mis-stated. Reflecting excursions about level c changes L at other levels, so conditioning on {max L ≤ K√n} is not invariant under that level's reflections. Use {L_c ≤ K√n} for each c, apply Hoeffding, take a union bound over at most 2n+1 levels, and add P(max L > K√n) separately.
- **What is actually needed is much weaker than Lemma 6:** P(D_𝐇 ≤ K) → 0 for each fixed K. The χ₃ identification (Jeulin/Vervaat) is not needed for the Theorem. For what it's worth, the numerics agree with it (§9: E x → 1.597).

Two ways to close the gap:
1. *Citation route.* Rotate the bridge at its first minimum. This gives a nonnegative Dyck path Y and an offset c′ ∈ [0, M_Y].
   - Each Y receives at most 2n bridges, and on average n + 1 = C(2n,n)/Cat_n. So the law of Y has density ≤ 2 with respect to the uniform Dyck path.
   - Then D_{𝐇(X)} = D^Y_{G_Y(c′)}.
   - Weak convergence of the profile of a uniform plane tree to Brownian-excursion local time (Drmota–Gittenberger, RSA 1997), together with ℓ > 0 inside the range, finishes the proof.
2. *Elementary route.* I have only sketched this and not checked it in full. In the tree of Y, D^Y_h is the size of generation h + 1, which equals S_{V≤h}. Here S is the breadth-first Łukasiewicz path, a uniform first-passage path, and V≤h is the number of vertices at depth ≤ h. The median condition T^Y_j ≥ c′ reads V≤j ≤ (n + 2 + j − c′)/2. So {D_𝐇 ≤ K} ⊂ {M_Y > C√n} ∪ {min_{|i − n/2| ≤ C√n + K} S_i ≤ K}, and both events have vanishing probability by elementary random-walk estimates.

## Conjectures

**C1: c = 1/(2√π). Correctly labelled a conjecture.**
- The heuristic's arithmetic checks:
  - the generic rule costs D + (D − 1) of 2(2D − 1) rotations, which is exactly ½;
  - the zero case saves 1/(2(2D − 1));
  - this gives E[1/(2(2D_𝐇−1))] → √(2/π)/(2√(2n)) = 1/(2√(πn)).
- It also needs exc-net = o(n^{−1/2}), which the text lists as item (ii).
- *Minor:* the fit gives χ²/dof = 47/11 ≈ 4.3. So the quoted ±0.0008 should be inflated by about √4.3 ≈ 2, to about ±0.0017. The agreement with 0.28209 survives.

**C2: Conjecture; numerics consistent.** My exact values of n·generic·(−1)^{n+1} for n = 8–12 are 0.261, 0.246, 0.258, 0.249, 0.257, consistent with ¼.

## Other minor issues

- The text refers to "the task" and to "your runs at n = 10⁵". Those runs are not in `data/` or `runs.sh`, so they cannot be reproduced.
- The `check_small.py` docstring says N ≤ 9, but the text claims n ≤ 10. I confirmed n = 10 independently.
- §9's "P(Z)" column, and the plain P(Z) in `mc.cpp`, use Wästlund's zero flag, which excludes the two extreme deals. §2's Z includes them. The difference is 2/C(2n,n), visible in `exact.txt` at n = 1 (0 vs 1 under "rot").
- In §9's table, the n = 16 entry for n^{1/4}δ_n is "—", although `exact.txt` has 0.7262.

## Verdict

**Not yet fully established, but nothing is fatal.**
- Given Wästlund's Theorems 8.1 and 9.1, the reduction is rigorous and I verified it both by hand and by exact computation for n ≤ 12. It goes from S̄_n → −½ to the single statement P(D_𝐇 ≤ K) → 0 for each fixed K, through L0–L5 and §8.
- That last statement is true and well supported numerically. In the write-up, however, it rests on L6, which is only a sketch and depends on a bridge local-time invariance principle (F2). F2 is neither proved nor precisely cited.

To finish the proof, replace §7 with one of the following:
1. A precise reference for F2 for SRW bridges (joint with the path, uniform in level), plus the corrected union bound in step 1.
2. The Dyck-path/plane-tree reduction above, with the density ≤ 2 argument, plus a citation of profile convergence (Drmota–Gittenberger).
3. The elementary breadth-first Łukasiewicz argument.

Any one of these, together with F1 at the single level q, closes the proof. Positivity at q also follows from Jeulin's identity ℓ^q = 2e_{1/2} > 0. Separately, the Status table should say "L6: sketch" until then.
