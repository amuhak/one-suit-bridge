import Whist.Averaging

/-!
# A memoized evaluator, proved equal to `V`

`V` itself is the plain minimax and is too slow for the kernel beyond `n = 4`. Here we
evaluate deals through their *pattern* (which of the cards `1..2k` the leader holds), with a
table of all patterns of each size stored in a binary trie. The kernel's evaluation cache
shares the trie, so each pattern is evaluated once. `fastSum_eq` proves `fastSum n = dealSum n`
for every `n`, so kernel `decide` on `fastSum` checks `dealSum`.

Correctness rests on order invariance (`V_map`): relabelling the cards by a map that is
strictly increasing on the cards in play does not change `V`.
-/

namespace Whist

/-- Binary trie keyed by boolean lists. -/
inductive Trie where
  | empty
  | leaf (v : Int)
  | node (t f : Trie)

def Trie.get : Trie → List Bool → Int
  | leaf v, [] => v
  | node t _, true :: p => t.get p
  | node _ f, false :: p => f.get p
  | _, _ => 0

/-- Trie holding `g (acc.reverse ++ p)` for every `p` of length `m` with `t` entries `true`. -/
def build (g : List Bool → Int) : Nat → Nat → List Bool → Trie
  | 0, _, acc => .leaf (g acc.reverse)
  | m + 1, t, acc =>
    .node (if t = 0 then .empty else build g m (t - 1) (true :: acc))
          (if t = m + 1 then .empty else build g m t (false :: acc))

/-- Delete the cards `a` and `b` from a pattern whose positions are numbered from `s`. -/
def del2 (a b : Nat) : Nat → List Bool → List Bool
  | _, [] => []
  | s, x :: xs => if s = a ∨ s = b then del2 a b (s + 1) xs else x :: del2 a b (s + 1) xs

/-- One minimax step on a pattern, looking up the values of the smaller patterns in `T`. -/
def step (T : Trie) (p : List Bool) : Int :=
  maxOver (fun a => minOver (fun b =>
    if a > b then 1 + T.get (del2 a b 1 p) else -1 - T.get ((del2 a b 1 p).map not))
    (cardsOf false 1 p)) (cardsOf true 1 p)

/-- `table k` holds the value of every pattern with `k` cards per hand. -/
def table : Nat → Trie
  | 0 => .leaf 0
  | k + 1 => build (step (table k)) (2 * k + 2) (k + 1) []

def fastSum (n : Nat) : Int := ((deals n).map fun d => (table n).get d).sum

/-! ## Correctness -/

theorem build_get (g : List Bool → Int) : ∀ (m t : Nat) (acc p : List Bool),
    p.length = m → p.count true = t → (build g m t acc).get p = g (acc.reverse ++ p)
  | 0, t, acc, p, hl, _ => by
    cases p with
    | nil => simp [build, Trie.get]
    | cons _ _ => simp at hl
  | m + 1, t, acc, p, hl, hc => by
    cases p with
    | nil => simp at hl
    | cons x p =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      cases x with
      | true =>
        have ht : t ≠ 0 := by simp at hc; omega
        simp only [build, ht, ite_false, Trie.get]
        rw [build_get g m (t - 1) (true :: acc) p hl (by simp at hc; omega)]
        simp
      | false =>
        have ht : t ≠ m + 1 := by
          have := List.count_le_length (a := true) (l := p); simp at hc; omega
        simp only [build, ht, ite_false, Trie.get]
        rw [build_get g m t (false :: acc) p hl (by simpa using hc)]
        simp

theorem maxOver_map (F : Nat → Int) (f : Nat → Nat) : ∀ l : List Nat,
    maxOver F (l.map f) = maxOver (fun a => F (f a)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := maxOver_map F f (b :: l)
    simp only [List.map_cons] at ih ⊢
    simp only [maxOver, ih]

theorem minOver_map (F : Nat → Int) (f : Nat → Nat) : ∀ l : List Nat,
    minOver F (l.map f) = minOver (fun a => F (f a)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := minOver_map F f (b :: l)
    simp only [List.map_cons] at ih ⊢
    simp only [minOver, ih]

theorem erase_map_of_inj (f : Nat → Nat) (a : Nat) : ∀ (l : List Nat),
    (∀ x ∈ l, f x = f a → x = a) → (l.map f).erase (f a) = (l.erase a).map f
  | [], _ => rfl
  | x :: l, h => by
    by_cases e : x = a
    · subst e; simp
    · have hne : f x ≠ f a := fun h' => e (h x (by simp) h')
      rw [List.map_cons, List.erase_cons_tail (by simpa using hne),
        List.erase_cons_tail (by simpa using e), List.map_cons,
        erase_map_of_inj f a l (fun y hy => h y (by simp [hy]))]

/-- **Order invariance.** Relabelling the cards by a map that is strictly increasing on the
cards in play does not change the value. -/
theorem V_map (f : Nat → Nat) : ∀ {n L R},
    (∀ x, x ∈ L ∨ x ∈ R → ∀ y, y ∈ L ∨ y ∈ R → x < y → f x < f y) →
    V n (L.map f) (R.map f) = V n L R
  | 0, _, _, _ => rfl
  | n + 1, L, R, hf => by
    rw [V_succ, V_succ, maxOver_map]
    refine maxOver_congr (fun _ => Iff.rfl) (fun a ha => ?_)
    rw [minOver_map]
    refine minOver_congr (fun _ => Iff.rfl) (fun b hb => ?_)
    have inj : ∀ x, x ∈ L ∨ x ∈ R → ∀ y, y ∈ L ∨ y ∈ R → f x = f y → x = y := by
      intro x hx y hy e
      rcases Nat.lt_trichotomy x y with h | h | h
      · have := hf x hx y hy h; omega
      · exact h
      · have := hf y hy x hx h; omega
    have hLe : (L.map f).erase (f a) = (L.erase a).map f :=
      erase_map_of_inj f a L (fun x hx => inj x (.inl hx) a (.inl ha))
    have hRe : (R.map f).erase (f b) = (R.erase b).map f :=
      erase_map_of_inj f b R (fun x hx => inj x (.inr hx) b (.inr hb))
    have hsub : ∀ x, x ∈ L.erase a ∨ x ∈ R.erase b → x ∈ L ∨ x ∈ R := by
      rintro x (h | h)
      · exact .inl (List.mem_of_mem_erase h)
      · exact .inr (List.mem_of_mem_erase h)
    unfold pay
    rw [hLe, hRe, V_map f (fun x hx y hy => hf x (hsub x hx) y (hsub y hy)),
      V_map f (fun x hx y hy => hf x (hsub x hx.symm) y (hsub y hy.symm))]
    have hab : f a > f b ↔ a > b := by
      constructor
      · intro h
        rcases Nat.lt_trichotomy a b with h' | h' | h'
        · have := hf a (.inl ha) b (.inr hb) h'; omega
        · subst h'; omega
        · exact h'
      · intro h; exact hf b (.inr hb) a (.inl ha) h
    by_cases h : a > b
    · rw [ite_eq_left h, ite_eq_left (hab.2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hab.1 h'))]

/-- Renumbering after deleting cards `a` and `b`. -/
def shift (a b c : Nat) : Nat := c - (if a < c then 1 else 0) - (if b < c then 1 else 0)

theorem cardsOf_del2 (r : Bool) (a b : Nat) (hab : a ≠ b) : ∀ (p : List Bool) (s t : Nat),
    t + (if a < s then 1 else 0) + (if b < s then 1 else 0) = s →
    cardsOf r t (del2 a b s p) = ((cardsOf r s p).filter (fun c => c != a && c != b)).map (shift a b)
  | [], _, _, _ => rfl
  | x :: xs, s, t, h => by
    by_cases hs : s = a ∨ s = b
    · have ih := cardsOf_del2 r a b hab xs (s + 1) t (by
        by_cases h1 : a < s <;> by_cases h2 : b < s <;>
          by_cases h3 : a < s + 1 <;> by_cases h4 : b < s + 1 <;> simp [h1, h2, h3, h4] at h ⊢ <;>
          omega)
      rw [del2, ite_eq_left hs, ih]
      rcases hs with rfl | rfl <;> by_cases hx : x = r <;> simp [cardsOf, hx]
    · have ih := cardsOf_del2 r a b hab xs (s + 1) (t + 1) (by
        by_cases h1 : a < s <;> by_cases h2 : b < s <;>
          by_cases h3 : a < s + 1 <;> by_cases h4 : b < s + 1 <;> simp [h1, h2, h3, h4] at h ⊢ <;>
          omega)
      have hft : shift a b s = t := by
        unfold shift
        by_cases h1 : a < s <;> by_cases h2 : b < s <;> simp [h1, h2] at h ⊢ <;> omega
      have hsa : s ≠ a := fun e => hs (.inl e)
      have hsb : s ≠ b := fun e => hs (.inr e)
      rw [del2, ite_eq_right hs]
      by_cases hx : x = r <;> simp [cardsOf, hx, ih, hsa, hsb, hft]

theorem shift_lt {a b c c' : Nat} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hca' : c' ≠ a)
    (hcb' : c' ≠ b) (h : c < c') : shift a b c < shift a b c' := by
  unfold shift; split <;> split <;> split <;> split <;> omega

theorem count_true_add_count_false (d : List Bool) :
    d.count true + d.count false = d.length := by
  induction d with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

/-- Deleting a leader card `a` and a follower card `b` from a deal of `k+1` cards per hand
gives a deal of `k` cards per hand, order-isomorphic to `(L − a, R − b)`. -/
theorem del2_facts {k : Nat} {p : List Bool} (hp : p ∈ deals (k + 1)) {a b : Nat}
    (ha : a ∈ leaderHand p) (hb : b ∈ followerHand p) :
    del2 a b 1 p ∈ deals k ∧
    leaderHand (del2 a b 1 p) = ((leaderHand p).erase a).map (shift a b) ∧
    followerHand (del2 a b 1 p) = ((followerHand p).erase b).map (shift a b) := by
  have hg := (good_of_mem_deals hp).1
  have hab : a ≠ b := hg.ne ha hb
  have ha1 : 1 ≤ a := (mem_cardsOf.1 ha).1
  have hb1 : 1 ≤ b := (mem_cardsOf.1 hb).1
  have h1 : 1 + (if a < 1 then 1 else 0) + (if b < 1 then 1 else 0) = 1 := by
    split <;> split <;> omega
  have hL : leaderHand (del2 a b 1 p) = ((leaderHand p).erase a).map (shift a b) := by
    rw [leaderHand, cardsOf_del2 true a b hab p 1 1 h1, ← leaderHand,
      hg.nodupL.erase_eq_filter]
    congr 1
    apply List.filter_congr
    intro c hc
    have : c ≠ b := hg.ne hc hb
    simp [this]
  have hR : followerHand (del2 a b 1 p) = ((followerHand p).erase b).map (shift a b) := by
    rw [followerHand, cardsOf_del2 false a b hab p 1 1 h1, ← followerHand,
      hg.nodupR.erase_eq_filter]
    congr 1
    apply List.filter_congr
    intro c hc
    have : c ≠ a := (hg.ne ha hc).symm
    simp [this]
  refine ⟨?_, hL, hR⟩
  have ct : (del2 a b 1 p).count true = k := by
    rw [← length_cardsOf true 1, ← leaderHand, hL, List.length_map,
      List.length_erase_of_mem ha, hg.lenL]; rfl
  have cf : (del2 a b 1 p).count false = k := by
    rw [← length_cardsOf false 1, ← followerHand, hR, List.length_map,
      List.length_erase_of_mem hb, hg.lenR]; rfl
  have := count_true_add_count_false (del2 a b 1 p)
  exact mem_deals.2 ⟨by omega, ct⟩

theorem map_not_mem_deals {k : Nat} {q : List Bool} (hq : q ∈ deals k) :
    q.map not ∈ deals k := by
  obtain ⟨hl, hc⟩ := mem_deals.1 hq
  have := count_true_map_not q
  exact mem_deals.2 ⟨by simp [hl], by omega⟩

/-- The table is correct on every deal. -/
theorem table_get : ∀ (k : Nat) (p : List Bool), p ∈ deals k →
    (table k).get p = V k (leaderHand p) (followerHand p)
  | 0, p, hp => by
    have := (mem_deals.1 hp).1
    cases p with
    | nil => rfl
    | cons => simp at this
  | k + 1, p, hp => by
    obtain ⟨hl, hc⟩ := mem_deals.1 hp
    have hg := (good_of_mem_deals hp).1
    rw [table, build_get _ _ _ _ _ (by rw [hl]; omega) hc, List.reverse_nil, List.nil_append,
      V_succ]
    unfold step
    refine maxOver_congr (fun _ => Iff.rfl) (fun a ha => ?_)
    refine minOver_congr (fun _ => Iff.rfl) (fun b hb => ?_)
    obtain ⟨hq, hLq, hRq⟩ := del2_facts hp ha hb
    have e1 := table_get k _ hq
    have e2 := table_get k _ (map_not_mem_deals hq)
    rw [leaderHand_map_not, followerHand_map_not] at e2
    -- `shift a b` is strictly increasing on the remaining cards
    have hab : a ≠ b := hg.ne ha hb
    have rest : ∀ x, x ∈ (leaderHand p).erase a ∨ x ∈ (followerHand p).erase b →
        x ≠ a ∧ x ≠ b := by
      rintro x (h | h)
      · have := (hg.nodupL.mem_erase_iff).1 h
        exact ⟨this.1, hg.ne this.2 hb⟩
      · have := (hg.nodupR.mem_erase_iff).1 h
        exact ⟨(hg.ne ha this.2).symm, this.1⟩
    have m1 := V_map (n := k) (shift a b) (L := (leaderHand p).erase a)
      (R := (followerHand p).erase b) (fun x hx y hy hxy =>
        shift_lt hab (rest x hx).1 (rest x hx).2 (rest y hy).1 (rest y hy).2 hxy)
    have m2 := V_map (n := k) (shift a b) (L := (followerHand p).erase b)
      (R := (leaderHand p).erase a) (fun x hx y hy hxy =>
        shift_lt hab (rest x hx.symm).1 (rest x hx.symm).2 (rest y hy.symm).1
          (rest y hy.symm).2 hxy)
    rw [hLq, hRq, m1] at e1
    rw [hLq, hRq, m2] at e2
    unfold pay
    rw [e1, e2]

/-- The memoized sum equals the plain minimax sum, for every `n`. -/
theorem fastSum_eq (n : Nat) : fastSum n = dealSum n := by
  unfold fastSum dealSum
  congr 1
  exact List.map_congr_left (fun d hd => table_get n d hd)

end Whist
