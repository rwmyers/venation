/-!
# The rules for ids, links and saved places

This is what `core/` has to do, written to be read. `verify/` proves that it does.
Ids are plain numbers here: the caller has already turned names into numbers.
-/

namespace Venation

/-- An arrow between two items. -/
structure Link where
  source : Nat
  target : Nat
deriving DecidableEq, Repr

/-- Where a saved box is. `row` stands for its position and size. -/
structure Place where
  item : Nat
  row : Nat
deriving DecidableEq, Repr

/-! ## What a valid graph is -/

/-- Every id is greater than all the ones before it. -/
def InOrder (ids : List Nat) : Prop := ids.Pairwise (· < ·)

/-- Both ends of a link exist. -/
def LinkOk (ids : List Nat) (link : Link) : Prop :=
  link.source ∈ ids ∧ link.target ∈ ids

/-- The ids are in order, and no link dangles. -/
def Valid (ids : List Nat) (links : List Link) : Prop :=
  InOrder ids ∧ ∀ link ∈ links, LinkOk ids link

/-! ## What the check answers -/

inductive Verdict where
  | valid
  | idsNotInOrder
  /-- The position of the first link that dangles. -/
  | brokenLink (position : Nat)
deriving DecidableEq, Repr

instance (ids : List Nat) : Decidable (InOrder ids) :=
  inferInstanceAs (Decidable (ids.Pairwise (· < ·)))

instance (ids : List Nat) (link : Link) : Decidable (LinkOk ids link) :=
  inferInstanceAs (Decidable (_ ∧ _))

def check (ids : List Nat) (links : List Link) : Verdict :=
  if InOrder ids then
    match links.findIdx? (fun link => ¬ LinkOk ids link) with
    | none => .valid
    | some position => .brokenLink position
  else
    .idsNotInOrder

/-- The saved places whose item still exists, unchanged and in the same order. -/
def keepPlaces (ids : List Nat) (places : List Place) : List Place :=
  places.filter (·.item ∈ ids)

/-! ## What follows -/

/-- Ids in order are never repeated. -/
theorem InOrder.nodup {ids : List Nat} (h : InOrder ids) : ids.Nodup :=
  h.imp Nat.ne_of_lt

/-- The check says valid exactly when the graph is. -/
theorem check_valid_iff (ids : List Nat) (links : List Link) :
    check ids links = .valid ↔ Valid ids links := by
  unfold check Valid
  by_cases order : InOrder ids
  · simp only [order, ite_true, true_and]
    cases found : links.findIdx? (fun link => ¬ LinkOk ids link) with
    | none => simpa [List.findIdx?_eq_none_iff] using found
    | some i =>
      obtain ⟨bound, bad, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      simp only [reduceCtorEq, false_iff]
      intro all
      exact absurd (all _ (List.getElem_mem bound)) (by simpa using bad)
  · simp [order]

/-- When the check names a link, that link dangles and every one before it is fine. -/
theorem check_brokenLink {ids : List Nat} {links : List Link} {i : Nat}
    (h : check ids links = .brokenLink i) :
    ∃ bound : i < links.length, ¬ LinkOk ids links[i] ∧
      ∀ j, (before : j < i) → LinkOk ids (links[j]'(Nat.lt_trans before bound)) := by
  unfold check at h
  split at h
  · split at h
    · simp at h
    · rename_i found
      cases h
      obtain ⟨bound, bad, before⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      exact ⟨bound, by simpa using bad, fun j hj => by simpa using before j hj⟩
  · simp at h

/-- A place is kept, as it was, exactly when its item still exists. -/
theorem mem_keepPlaces {ids : List Nat} {places : List Place} {place : Place} :
    place ∈ keepPlaces ids places ↔ place ∈ places ∧ place.item ∈ ids := by
  simp [keepPlaces]

end Venation
