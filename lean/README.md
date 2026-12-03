# Two-person single-suit whist in Lean 4

Lean 4.36.0 with Mathlib (tag `v4.36.0`, same toolchain). No `sorry`, no `native_decide`, no
`axiom`. Wästlund's Theorems 8.1 + 9.1 are stated as `WastlundHyp` and proved for every deal in
`Whist/W91/` (`W91.wastlundHyp`). Theorems in the older files still take it as an explicit argument,
which theorems that need it take as an argument.

## Check

```sh
cd lean
lake exe cache get              # downloads Mathlib's oleans; Mathlib is never built from source
lake build                      # ~90 s clean (Mathlib cached); Computations and WastlundCheck dominate
lake env lean CheckAxioms.lean  # axioms of the main theorems
```

If `lake` is not on PATH, use `~/.elan/bin/lake`. The lakefile passes `--threads=8` to Lean.
`Whist/MathlibDeps.lean` (the single file that imports Mathlib) triggers Lake's "designed for
use with the module system" warning; it is harmless.

## Definitions

**The game** (`Whist/Basic.lean`). `V n L R` is the full minimax with `n` cards per hand:
`V 0 _ _ = 0` and
`V (n+1) L R = maxOver (fun a => minOver (fun b => if a > b then 1 + V n (L.erase a) (R.erase b) else -1 - V n (R.erase b) (L.erase a)) R) L`.
`value L R := V L.length L R`.

**Deals** (`Whist/Deals.lean`). A deal of `1..2n` is a `List Bool` of length `2n` with `n`
entries `true`; the leader holds the `true` positions, the follower the rest.
`dealSum n = Σ_{d ∈ deals n} V n (leaderHand d) (followerHand d)`. Faithfulness lemmas:
`mem_deals` (`d ∈ deals n ↔ d.length = 2n ∧ d.count true = n`), `nodup_deals`, and
`good_of_mem_deals` (both hands have `n` distinct cards, are disjoint, and cover `{1..2n}`).
`Good n L R`: both hands have length `n`, neither repeats a card, and they are disjoint.

**Wästlund's quantities** (`Whist/Wastlund.lean`; J. Wästlund, *A solution of two-person
single-suit whist*, EJC 12 (2005) #R43). West = the leader. All are computable.

| Lean | Paper | Note |
|---|---|---|
| `wCard d i`, `eCard d j` | `W_i`, `E_j` | `i`-th lowest card, 1-indexed |
| `A n d i j` | `A_{i,j}` | `+1` if `W_i > E_j`, else `−1`; `0` outside `1..n` |
| `T n d k` | `T_k` (p. 6) | `Σ_{i=1}^n A(i, i+k)` (zero padding = the diagonal) |
| `Hbars n d`, `Hlo`, `Hhi` | `(H̲, H̄)` (p. 8) | all-West-high, all-East-high, `T_k = 0`, sign change, searched over `−n < k < n` |
| `eastAce n d` | East has the ace | `W_n < E_n` |
| `condE1..3`, `condW1..3` | Thm 9.1 conditions | condition 3 searches `k ∈ [1, n]`; `condE3_iff`/`condW3_iff` prove this equals "∃ k ∈ ℤ" |
| `H n d` | `H` (Thm 9.1) | common value if `H̲ = H̄`, else the ace rule with the conditions |
| `HypAt n d` | Thm 8.1 at `d` | `V(L,R) = 2⌊(n+H)/2⌋ − n` and `V(R,L) = −(2⌈(n+H)/2⌉ − n)` |
| `WastlundHyp` | Thms 8.1 + 9.1 | `∀ n, ∀ d ∈ deals n, HypAt n d` |

`Int` division by `2` rounds toward `−∞`, so `x / 2 = ⌊x/2⌋` and `(x+1) / 2 = ⌈x/2⌉`.
`H` agrees with `../enumerate/wastlund.py` on every deal with `n ≤ 7`.

**The bridge** (`Whist/Bridge.lean`; `proof/limit.md` §0, §2). Card `r` is a step `−1` if West
holds it, `+1` if East does.

| Lean | Math |
|---|---|
| `bridge d` | `[X_0, …, X_{2n}]` |
| `pathMin d`, `pathMax d` | `m`, `M` |
| `downLevels d` | `[d_1, …, d_n]`, level after the `i`-th down-step |
| `D d c`, `N d k` | `D_c = #{i : d_i = c}`, `N_k = #{i : d_i ≥ k}` |
| `Tp n d k` | `2N_k − n + k` for every integer `k` |
| `median n d` | `𝐇 = max {k ∈ [m, M] : Tp k ≥ 0}` |

**Decomposition** (`Whist/Median.lean`, `Whist/Decomposition.lean`; `limit.md` §3).
`zeroCase` = **Z** (`Tp k = 0` for some `k ∈ [m, M]`); `aceW` = `a` (`1` iff West holds the
ace); `exc` = **Exc** (not **Z**, and Thm 9.1's exceptional branch fires: East ace and
`H = H̄`, or West ace and `H = H̲`); `gc = 1[n + 𝐇 + a odd]`; `oddH = 1[n + H odd]`;
`dealCount n p = #{d ∈ deals n : p d}`.

## Theorems

"Proved" means for all `n`, with no hypothesis.

| Theorem | File | Statement | Status |
|---|---|---|---|
| `value_246`, `value_346`, `value_2468` | Computations | `V({2,4,6},{1,3,5}) = 1`, `V({3,4,6},{1,2,5}) = 1`, `V({2,4,6,8},{1,3,5,7}) = 0` | `decide +kernel` |
| `dealSum_1` … `dealSum_4` | Computations | `dealSum n = 0, −2, −4, −24` | `decide +kernel` on `V` |
| `dealSum_5`, `dealSum_6` | Computations | `dealSum n = −72, −338` | `decide +kernel` via `fastSum_eq` |
| `fastSum_eq`, `table_get` | Fast | memoized evaluator equals `V` on every deal | proved |
| `V_map` | Fast | relabelling cards monotonically preserves `V` | proved |
| `V_add_V_le` | LeadLemma | `Good n L R → V(L,R) + V(R,L) ≤ 0` | proved |
| `mono` | LeadLemma | raising a card never lowers its holder's value | proved |
| `V_add_V_ge` | LeadLemma | `Good n L R → −2 ≤ V(L,R) + V(R,L)` | proved |
| `V_parity` | LeadLemma | `V n L R ≡ n (mod 2)` | proved |
| `lead_lemma` | LeadLemma | `Good n L R → V(L,R) + V(R,L) ∈ {0, −2}` | proved |
| `averaging` | Averaging | `dealSum n = −#{d : V(L,R) + V(R,L) = −2}` | proved |
| `interlaced_evens`, `interlaced_odds` | Interlaced | report §5: `V(evens, odds) = n mod 2` on `1..2n`; `V(odds, evens) = V(evens, odds) − 2` for `n ≥ 1` | proved |
| `wastlundHyp_le_6` | WastlundCheck | `HypAt n d` for every deal with `n ≤ 6` | `decide +kernel` up to `n = 6` (`n = 7` needs >46 GB of kernel memory; not attempted further) |
| `checkHyp_sound` | WastlundCheck | the Boolean check implies `HypAt` (via `table_get`) | proved |
| `T_eq_Tp` | Bridge | Lemma 1: `T_k = 2N_k − n + k` for `\|k\| ≤ n` | proved |
| `T_modEq`, `Tp_modEq` | Bridge | `T_k ≡ n + k [ZMOD 2]` | proved |
| `Tp_of_le_min`, `Tp_of_max_le` | Bridge | `T_k = n + k` for `k ≤ m`; `T_k = k − n` for `k ≥ M` | proved |
| `Tp_succ`, `Tp_succ_lt` | Bridge | `T_{k+1} = T_k + 1 − 2D_k`; strictly decreasing on `[m, M]` | proved |
| `D_pos`, `N_eq_D_add_N` | Bridge | `D_k ≥ 1` on `[m, M)`; `N_k = D_k + N_{k+1}` | proved |
| `pathMin_ge`, `pathMax_le` | Bridge | `−n ≤ m ≤ 0 ≤ M ≤ n` | proved |
| `median_spec`, `median_eq_of` | Bridge | characterisation of `𝐇` | proved |
| `Hbars_cases` | Median | **Z**: `H̲ = H̄ = 𝐇`, `T_𝐇 = 0`; else `H̲ = 𝐇`, `H̄ = 𝐇 + 1`, `T_𝐇 > 0 > T_{𝐇+1}` | proved |
| `Hlo_eq_median` | Median | `𝐇 = H̲` (L6.md §6) | proved |
| `condE3_iff`, `condW3_iff` | Median | given condition 1, the bounded search in condition 3 is the paper's "there is an integer `k`" | proved |
| `H_generic` | Decomposition | Lemma 2(1): not **Z**, not **Exc** ⇒ `H = 𝐇 + a` | proved |
| `H_zero` | Decomposition | Lemma 2(2): **Z** ⇒ `H = 𝐇` and `n + H` even | proved |
| `H_exc` | Decomposition | **Exc** ⇒ `H = 𝐇 + 1 − a` | proved |
| `exc_east`, `exc_west` | Decomposition | Lemma 2(3): **Exc** ⇒ `T_{𝐇+1} ∈ {−1,−2}` (East ace), `T_𝐇 ∈ {1,2}` (West ace) | proved |
| `star_pointwise` | Decomposition | (★) at one deal: `1[n+H odd] = gc − 1[Z,a=1] − 1[Exc,gc=1] + 1[Exc,gc=0]` | proved |
| `star_count` | Decomposition | `#{n+H odd} = #{gc} − #{Z,a=1} − #{Exc,gc=1} + #{Exc,gc=0}` | proved |
| `star_identity` | Decomposition | (★) × `2C(2n,n)`: `C − 2#{n+H odd} = Σ_d (−1)^{n+𝐇+a} + 2#{Z,a=1} + 2(#{Exc,gc=1} − #{Exc,gc=0})` | proved |
| `dealSum_eq_neg_count_oddH_of` | Decomposition | if `HypAt` holds on all deals of size `n`, `dealSum n = −#{n+H odd}` | proved (hypothesis per `n`) |
| `dealSum_eq_neg_count_oddH` | Decomposition | L0: `dealSum n = −#{n+H odd}` | takes `WastlundHyp`; `dealSum_eq_neg_count_oddH'` (W91/Main) is unconditional |
| `dealSum_decomposition` | Decomposition | L0 + (★): `dealSum n = −(#{gc} − #{Z,a=1} − #{Exc,gc=1} + #{Exc,gc=0})` | takes `WastlundHyp`; `dealSum_decomposition'` is unconditional |
| `W91.wastlundHyp` | W91/Main | **Wästlund's Theorems 8.1 + 9.1: `HypAt n d` for every `n` and deal** | proved |
| `W91.value` | W91/Main | `V = 2⌊(n+H)/2⌋ − n` on every deal | proved |
| `dealSum_decomposition_le_6` | Decomposition | the same for `n ≤ 6` | `decide +kernel` up to `n = 6` |

**The rest of Wästlund's paper, and the report's Lemma 2.1** (`Whist/Paper/`, all proved for every `n`):

| File | Paper | Statement |
|---|---|---|
| `Pruning` | report Lemma 2.1 | the follower's lowest winning card beats any higher winning card; the lowest card beats any other losing card (`follower_win`, `follower_lose`, `follower_opt_*`); leads from one run are equivalent (`leader_run`) |
| `Normal` | Prop. 4.1, Lemma 5.1, Thms 8.2, 8.3 | the normal strategy itself (any tie-break) secures `⌊(n+H̲)/2⌋` / `⌈(n+H̲)/2⌉` tricks against every defence; the four-game totals; T after a trick; the normal lead maximises the sum of `A'` |
| `Greedy` | Thms 6.1, 6.2 | Greedy Whist value `F n H_Greedy` / `G n H_Greedy`; for odd `n` the same player takes the majority whoever leads |
| `HoldUp` | Lemma 9.3, Thm 9.4 | no point holding up when the opponent leads his smallest card, or when one can win with a card other than the ace |
| `FiveCard` | Thms 7.1, 7.2 | Five-card: with `T_0 > 0` West wins, `< 0` East wins, `= 0` the leader wins; the normal strategy is optimal in Generalized Greedy Whist for every order-preserving score on `L_n` (saddle-point form) |
| `Linear` | Thm 10.1 | the paper's one-pass T-array procedure equals `T_k`; `A_{ij} = 1 ↔ S(i+j−1) > j−i`; a one-pass `HF = H` |

**The limit** (`Whist/Limit/`, `proof/limit.md` §4–§8, `proof/L6.md`; all proved):

| Theorem | File | Statement |
|---|---|---|
| `limit_half` | Main | **`dealSum n / C(2n,n) → −1/2`** (`Filter.Tendsto … atTop (𝓝 (−1/2))`) |
| `median_rot`, `aceW_rot`, `nearZero_rot`, `sum_rot` | Rot | L3: rotating a deal to start after card `r` shifts every level by `X_r`; `𝐇(ρ_r ξ) = G(X_r) − X_r` |
| `gen_bound` | Generic | L4: `2n·\|Σ_deals (−1)^{n+𝐇+a}\| ≤ Q = Σ_deals Σ_c \|U_c − D_c\|` |
| `sum_vis_sq`, `Q_le` | Pairs | `Σ_deals (U_c − D_c)² = Σ_deals L_c`; `Q ≤ C√(2n(2ρ+1)) + 2n·#{H* > ρ}` |
| `count_hstar`, `choose_sq_le`, `four_pow_le` | Tail | `#{H* > ρ}(n + (ρ+1)²) ≤ 2nC`; `C(N,j)²(N+1) ≤ 4^N`; `4^n ≤ 2nC(2n,n)` |
| `nz_bound`, `zero_nz`, `exc_nz` | NearZero | L5: **Z**, **Exc** ⊂ **NZ**; `(2K+1)2n#NZ ≤ (2K+1)2n#{D_𝐇 ≤ K} + 10nC + 10(2K+1)Q` |
| `lemmaA`, `Dmed_zero` | LemmaA | L6 Lemma A as an injection into rotated walks starting on the edge `{0,1}` |
| `split_bound` | Split | such walks with `D_0 = k`, `N_0 = k+U` number at most `Cat_k(U)·Cat_k(n−k−U)` |
| `cycle_bound` | Cycle | cycle lemma: `(2j+k)·Cat_k(j) ≤ k·C(2j+k, j)` |

Lemma 2 and (★) are facts about `H` as defined by Theorem 9.1's rule, so they need no
hypothesis; `WastlundHyp` is needed only to identify the lead's cost with `1[n + H odd]`.

**Axioms.** `value_*` and `dealSum_1..4` use no axioms; everything else uses at most
`propext`, `Classical.choice`, `Quot.sound` (see `CheckAxioms.lean`).
`decide +kernel` makes the kernel evaluate the decision procedure itself; nothing compiled is
trusted.

## Proof notes

- **Wästlund's theorems** (`Whist/W91/`, ~4900 lines). Induction on `n` (`Main.lean`). By
  induction, each first-trick payoff is a function of `H` of the remaining deal (`payD`), so the
  step reduces to two statements about `H` alone: West on lead can secure `F(H)`
  (`LeadGe`), and West playing second can secure `G(H)` (`SecondGe`); the upper bound is
  `SecondGe` for the swapped deal (`Symm.lean`: `H ↦ −H`). The remaining deal enters only through
  its matrix (`IsDel`: row `i` and column `j` deleted). `P82.lean` is Theorem 8.2 (the normal
  strategy secures `H̲`); `CaseI..IV.lean` are the four classes of Theorem 9.1 on which
  `H = H̄`. Every reply is handled directly, so Lemma 9.3 (a game-level argument) is not needed.
  Two subcases of Case IV(W) (`h̄ ∈ {0, 1}`, East takes with the ace) are proved by a different
  route from the paper's (`CaseIV.lean`).

- **The limit** (`Whist/Limit/`, ~3200 lines). Pure counting until `Main.lean`. It follows
  `limit.md` with three changes: L4's second moment comes from an exact identity (reflecting the
  walk between any two visits to level `c` is an involution that flips one sign), not from
  excursion signs; the tail of the maximum is a reflection injection plus
  `C(2n,n+h)(n+h²) ≤ nC(2n,n)`, not a Gaussian integral; and L6 uses only the cycle-lemma upper
  bound and `C(N,j)²(N+1) ≤ 4^N`. No rate is proved in Lean: `Main.lean` takes `ρ ≈ A√n`
  and lets `n → ∞`, then `A`, then `K → ∞`.

- **Lead never helps.** With distinct cards, `V(L,R)` is max-min and `−V(R,L)` is min-max of the
  same payoff matrix (`pay_swap`), so no induction is needed.
- **Lead costs at most one trick** and **monotonicity** go by joint induction
  (`mono_and_leadCost`). Monotonicity at `n+1` needs the lower bound at `n` (when `x < b < y`, the
  raised card turns a lost trick into a won one). The lower bound at `n+1` comes from leading
  the lowest card `ℓ`: against any reply `b`, `pay(ℓ,b) ≥ pay(a,b) − 2` for every `a`, using
  monotonicity at `n` (`L − ℓ` beats `L − a`) and the upper bound at `n`.
- **Memoized evaluator.** `table k` is a trie over all deal patterns with `k` cards per hand.
  The kernel's evaluation cache shares it, so each pattern is computed once. Run times:
  `n = 5` ~7 s and `n = 6` ~46 s, against ~13 s for `n = 4` and an estimated ~20 min for
  `n = 5` by brute force. `checkHyp n` reuses the same table for both leads.
- **Lemma 1.** `cmp_westE`: `E_j < W_i` iff at least `j` East cards lie below `W_i`
  (`e_i ≥ j`), so `A_{i,i+k} = +1` iff `d_i = e_i − i ≥ k`. Out-of-range diagonal entries are
  where `d_i < k` (top) or `d_i ≥ k` (bottom) is forced, which gives the `+k`.
- **`𝐇 = H̲`.** Off the all-high deals the corner entries give `T_{n−1} = −1` and
  `T_{1−n} = +1`, hence `−n < m` and `M < n`; then the zero or sign change that Wästlund's scan
  finds lies in `[m, M]`, where `T` is strictly decreasing.
