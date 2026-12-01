import Whist.Basic

/-! Basic facts about `maxOver` / `minOver`. -/

namespace Whist

theorem le_maxOver {f : Nat → Int} : ∀ {l : List Nat} {a : Nat}, a ∈ l → f a ≤ maxOver f l
  | [], _, h => absurd h List.not_mem_nil
  | [c], a, h => by simp at h; subst h; simp [maxOver]
  | c :: d :: l, a, h => by
      simp only [maxOver]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := le_maxOver (f := f) h; omega

theorem maxOver_mem {f : Nat → Int} : ∀ {l : List Nat}, l ≠ [] → ∃ a ∈ l, maxOver f l = f a
  | [], h => absurd rfl h
  | [c], _ => ⟨c, by simp, rfl⟩
  | c :: d :: l, _ => by
      obtain ⟨a, ha, he⟩ := maxOver_mem (f := f) (l := d :: l) (by simp)
      simp only [maxOver]
      by_cases hc : f c ≤ maxOver f (d :: l)
      · exact ⟨a, List.mem_cons_of_mem _ ha, by omega⟩
      · exact ⟨c, by simp, by omega⟩

theorem minOver_le {f : Nat → Int} : ∀ {l : List Nat} {a : Nat}, a ∈ l → minOver f l ≤ f a
  | [], _, h => absurd h List.not_mem_nil
  | [c], a, h => by simp at h; subst h; simp [minOver]
  | c :: d :: l, a, h => by
      simp only [minOver]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := minOver_le (f := f) h; omega

theorem minOver_mem {f : Nat → Int} : ∀ {l : List Nat}, l ≠ [] → ∃ a ∈ l, minOver f l = f a
  | [], h => absurd rfl h
  | [c], _ => ⟨c, by simp, rfl⟩
  | c :: d :: l, _ => by
      obtain ⟨a, ha, he⟩ := minOver_mem (f := f) (l := d :: l) (by simp)
      simp only [minOver]
      by_cases hc : f c ≤ minOver f (d :: l)
      · exact ⟨c, by simp, by omega⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, by omega⟩

/-- Comparing two maxima: every entry on the left is dominated by some entry on the right. -/
theorem maxOver_le_maxOver {f g : Nat → Int} {l l' : List Nat} (hl : l ≠ [])
    (h : ∀ a ∈ l, ∃ a' ∈ l', f a ≤ g a') : maxOver f l ≤ maxOver g l' := by
  obtain ⟨a, ha, he⟩ := maxOver_mem (f := f) hl
  obtain ⟨a', ha', hle⟩ := h a ha
  have := le_maxOver (f := g) ha'
  omega

/-- Comparing two minima: every entry on the right dominates some entry on the left. -/
theorem minOver_le_minOver {f g : Nat → Int} {l l' : List Nat} (hl' : l' ≠ [])
    (h : ∀ a' ∈ l', ∃ a ∈ l, f a ≤ g a') : minOver f l ≤ minOver g l' := by
  obtain ⟨a', ha', he⟩ := minOver_mem (f := g) hl'
  obtain ⟨a, ha, hle⟩ := h a' ha'
  have := minOver_le (f := f) ha
  omega

theorem maxOver_congr {f g : Nat → Int} {l l' : List Nat} (hm : ∀ a, a ∈ l ↔ a ∈ l')
    (h : ∀ a ∈ l, f a = g a) : maxOver f l = maxOver g l' := by
  cases l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons c _ => exact absurd ((hm c).2 (by simp)) List.not_mem_nil
  | cons c t =>
    have hl' : l' ≠ [] := by
      intro e; subst e; exact List.not_mem_nil ((hm c).1 (by simp))
    have h1 := maxOver_le_maxOver (f := f) (g := g) (l' := l') (List.cons_ne_nil c t)
      (fun a ha => ⟨a, (hm a).1 ha, by rw [h a ha]; exact Int.le_refl _⟩)
    have h2 := maxOver_le_maxOver (f := g) (g := f) (l' := c :: t) hl'
      (fun a ha => ⟨a, (hm a).2 ha, by rw [h a ((hm a).2 ha)]; exact Int.le_refl _⟩)
    omega

theorem minOver_congr {f g : Nat → Int} {l l' : List Nat} (hm : ∀ a, a ∈ l ↔ a ∈ l')
    (h : ∀ a ∈ l, f a = g a) : minOver f l = minOver g l' := by
  cases l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons c _ => exact absurd ((hm c).2 (by simp)) List.not_mem_nil
  | cons c t =>
    have hl' : l' ≠ [] := by
      intro e; subst e; exact List.not_mem_nil ((hm c).1 (by simp))
    have h1 := minOver_le_minOver (f := f) (g := g) (l := c :: t) hl'
      (fun a ha => ⟨a, (hm a).2 ha, by rw [h a ((hm a).2 ha)]; exact Int.le_refl _⟩)
    have h2 := minOver_le_minOver (f := g) (g := f) (l := l') (List.cons_ne_nil c t)
      (fun a ha => ⟨a, (hm a).1 ha, by rw [h a ha]; exact Int.le_refl _⟩)
    omega

/-- A nonempty list of naturals has a least element. -/
theorem exists_least : ∀ {l : List Nat}, l ≠ [] → ∃ m ∈ l, ∀ a ∈ l, m ≤ a
  | [], h => absurd rfl h
  | [c], _ => ⟨c, by simp, by simp⟩
  | c :: d :: l, _ => by
      obtain ⟨m, hm, hle⟩ := exists_least (l := d :: l) (by simp)
      by_cases hc : c ≤ m
      · refine ⟨c, by simp, fun a ha => ?_⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · have := hle a ha; omega
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun a ha => ?_⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · exact hle a ha

end Whist
