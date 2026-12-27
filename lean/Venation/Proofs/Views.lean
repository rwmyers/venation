import Venation.Views

namespace Venation

/-! ## Moving ids -/

theorem same_of_nodup_map {f : α → Nat} : ∀ {l : List α} {a b : α},
    (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, a, b, once, ha, hb, same => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · rfl
    · exact absurd same.symm (once.1 b inB)
    · exact absurd same (once.1 a inA)
    · exact same_of_nodup_map once.2 inA inB same

theorem moved_of_mem {moves : List Move} {move : Move}
    (once : (moves.map (·.old)).Nodup) (h : move ∈ moves) : moved moves move.old = move.new := by
  unfold moved
  cases found : moves.find? (·.old == move.old) with
  | none => exact absurd (List.find?_eq_none.mp found move h) (by simp)
  | some other =>
    have same : other.old = move.old := by simpa using List.find?_some found
    rw [same_of_nodup_map once (List.mem_of_find?_eq_some found) h same]; rfl

theorem moved_of_not_mem {moves : List Move} {id : Nat} (h : id ∉ moves.map (·.old)) :
    moved moves id = id := by
  unfold moved
  have : moves.find? (·.old == id) = none := by
    rw [List.find?_eq_none]
    intro move hm same
    exact h (List.mem_map.mpr ⟨move, hm, by simpa using same⟩)
  rw [this]; rfl

/-- An id ends up somewhere because it moved there, or because it was there and stayed. -/
theorem moved_cases {moves : List Move} (once : (moves.map (·.old)).Nodup) (id : Nat) :
    (∃ move ∈ moves, move.old = id ∧ moved moves id = move.new) ∨
      (id ∉ moves.map (·.old) ∧ moved moves id = id) := by
  by_cases h : id ∈ moves.map (·.old)
  · obtain ⟨move, hm, rfl⟩ := List.mem_map.mp h
    exact .inl ⟨move, hm, rfl, moved_of_mem once hm⟩
  · exact .inr ⟨h, moved_of_not_mem h⟩

/-! ## Moving places -/

theorem isTaken_iff {moves : List Move} {places : List Place} {id : Nat} :
    isTaken moves places id = true ↔
      ∃ move ∈ moves, move.new = id ∧ (placeOf places move.old).isSome := by
  simp [isTaken]

theorem placeOf_none {places : List Place} {id : Nat} :
    placeOf places id = none ↔ ∀ place ∈ places, place.item ≠ id := by
  simp [placeOf]

/-- If only `source` ends up at `target`, then `target` gets the place of `source`. -/
theorem placeOf_moved {taken : Nat → Bool} {to : Nat → Nat} {source target : Nat}
    (stays : taken source = false) (goes : to source = target) :
    ∀ {places : List Place},
      (∀ place ∈ places, taken place.item = false → to place.item = target →
        place.item = source) →
      placeOf ((places.filter fun place => !taken place.item).map fun place =>
        { place with item := to place.item }) target = placeOf places source
  | [], _ => rfl
  | place :: places, only => by
    have ih := placeOf_moved stays goes (places := places)
      fun p hp => only p (List.mem_cons_of_mem _ hp)
    by_cases here : place.item = source
    · simp [placeOf, here, stays, goes]
    · have away : taken place.item = false → to place.item ≠ target :=
        fun free same => here (only place (by simp) free same)
      unfold placeOf at ih ⊢
      cases free : taken place.item with
      | true => simpa [free, here] using ih
      | false => simpa [free, here, away free] using ih

variable {exist : List Nat} {moves : List Move} {places : List Place}

theorem movePlaces_old_wins (ok : MovesOk exist moves) {move : Move} (h : move ∈ moves)
    (has : (placeOf places move.old).isSome) :
    placeOf (movePlaces moves places) move.new = placeOf places move.old := by
  apply placeOf_moved
  · rw [Bool.eq_false_iff]
    intro taken
    obtain ⟨other, ho, same, _⟩ := isTaken_iff.mp taken
    exact ok.apart other ho (same ▸ List.mem_map_of_mem h)
  · exact moved_of_mem ok.oldOnce h
  · intro place _ free goes
    rcases moved_cases ok.oldOnce place.item with ⟨other, ho, eq, to⟩ | ⟨_, stays⟩
    · rw [← eq, same_of_nodup_map ok.newOnce ho h (to ▸ goes)]
    · rw [stays] at goes
      rw [isTaken_iff.mpr ⟨move, h, goes.symm, has⟩] at free
      cases free

theorem movePlaces_others_stay (ok : MovesOk exist moves) {id : Nat}
    (notOld : id ∉ moves.map (·.old)) (notNew : id ∉ moves.map (·.new)) :
    placeOf (movePlaces moves places) id = placeOf places id := by
  apply placeOf_moved
  · rw [Bool.eq_false_iff]
    intro taken
    obtain ⟨other, ho, same, _⟩ := isTaken_iff.mp taken
    exact notNew (List.mem_map.mpr ⟨other, ho, same⟩)
  · exact moved_of_not_mem notOld
  · intro place _ _ goes
    rcases moved_cases ok.oldOnce place.item with ⟨other, ho, _, to⟩ | ⟨_, stays⟩
    · exact absurd (List.mem_map.mpr ⟨other, ho, to ▸ goes⟩) notNew
    · exact stays ▸ goes

theorem movePlaces_new_keeps (ok : MovesOk exist moves) {move : Move} (h : move ∈ moves)
    (hasNot : placeOf places move.old = none) :
    placeOf (movePlaces moves places) move.new = placeOf places move.new := by
  apply placeOf_moved
  · rw [Bool.eq_false_iff]
    intro taken
    obtain ⟨other, ho, same, has⟩ := isTaken_iff.mp taken
    rw [same_of_nodup_map ok.newOnce ho h same, hasNot] at has
    cases has
  · exact moved_of_not_mem (ok.apart move h)
  · intro place hp _ goes
    rcases moved_cases ok.oldOnce place.item with ⟨other, ho, eq, to⟩ | ⟨_, stays⟩
    · have := same_of_nodup_map ok.newOnce ho h (to ▸ goes)
      exact absurd (this ▸ eq).symm (placeOf_none.mp hasNot place hp)
    · exact stays ▸ goes

theorem moved_ne_old (ok : MovesOk exist moves) {move : Move} (h : move ∈ moves) (id : Nat) :
    moved moves id ≠ move.old := by
  intro same
  rcases moved_cases ok.oldOnce id with ⟨other, ho, _, to⟩ | ⟨out, stays⟩
  · exact ok.apart other ho (to ▸ same ▸ List.mem_map_of_mem h)
  · exact out (stays ▸ same ▸ List.mem_map_of_mem h)

theorem movePlaces_old_leaves (ok : MovesOk exist moves) {move : Move} (h : move ∈ moves) :
    placeOf (movePlaces moves places) move.old = none := by
  rw [placeOf_none]
  intro place hp
  obtain ⟨before, _, rfl⟩ := List.mem_map.mp hp
  exact moved_ne_old ok h _

/-! ## Accepting -/

theorem acceptRename_some {view after : View} (h : acceptRename exist moves view = some after) :
    MovesOk exist moves ∧ after.places = movePlaces moves view.places ∧
      after.known = (view.known.map (moved moves)).eraseDups ∧
      after.hidden = (view.hidden.map (moved moves)).eraseDups := by
  unfold acceptRename at h
  split at h
  · rename_i ok
    cases h
    exact ⟨ok, rfl, rfl, rfl⟩
  · cases h

/-! ## Saving -/

theorem placeOf_filter {keep : Nat → Bool} {id : Nat} (kept : keep id = true) :
    ∀ {places : List Place},
      placeOf (places.filter fun place => keep place.item) id = placeOf places id
  | [] => rfl
  | place :: places => by
    have ih := placeOf_filter kept (places := places)
    unfold placeOf at ih ⊢
    by_cases here : place.item = id
    · simp [here, kept]
    · cases k : keep place.item <;> simpa [k, here] using ih

/-! ## Suggesting -/

/-- No class of `a` is in `b`. -/
def Pair.Apart (a b : Pair) : Prop := a.old ≠ b.old ∧ a.new ≠ b.new

theorem takeFree_mem : ∀ {pairs taken : List Pair} {pair : Pair},
    pair ∈ takeFree taken pairs → pair ∈ taken ∨ pair ∈ pairs
  | [], _, _, h => .inl h
  | first :: rest, taken, pair, h => by
    unfold takeFree at h
    split at h
    · exact (takeFree_mem h).imp_right (List.mem_cons_of_mem _)
    · rcases takeFree_mem h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (by simp_all)
      · exact .inr (List.mem_cons_of_mem _ h)

theorem takeFree_apart : ∀ {pairs taken : List Pair},
    taken.Pairwise Pair.Apart → (takeFree taken pairs).Pairwise Pair.Apart
  | [], _, h => h
  | first :: rest, taken, h => by
    unfold takeFree
    split
    · exact takeFree_apart h
    · rename_i free
      refine takeFree_apart (List.pairwise_append.mpr ⟨h, by simp, ?_⟩)
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, not_exists, not_and,
        not_or] at free
      exact free a ha

end Venation
