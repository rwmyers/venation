import Venation.Proofs.Graph
import Venation.Proofs.Calls
import Venation.Proofs.Views
import Venation.Proofs.Lookup

/-!
# What follows from the rules

The spec's statements, about the model. `verify/` will show that the Rust follows the model, and
then they hold for the Rust too. The proofs are in `Proofs/`, and Lean checks them.
-/

namespace Venation

/-! ## 1. Nothing dangles -/

/-- The check passes exactly the valid graphs. -/
theorem check_passes_iff_valid (g : Graph) : check g = none ↔ Valid g := check_none

/-- In a valid graph, no id is used twice. -/
theorem ids_used_once {g : Graph} (valid : Valid g) : (g.items.map (·.id)).Nodup :=
  valid.ids.imp Nat.ne_of_lt

/-- When the check fails, the entry it points at does break the rule it names. -/
theorem check_tells_the_truth {g : Graph} {p : Problem} (h : check g = some p) : p.IsReal g :=
  check_some h

/-! ## 2. Certain means one -/

/-- A certain call has one target, found by its full name. If that can be replaced in a
subclass, then the code named that exact method. -/
theorem certain_call {p : Program} {found : Found}
    (h : (decideCall p found).certainty = .certain) :
    ∃ f ∈ p.functions, (decideCall p found).targets = [f.id] ∧ f.id ∈ found.functions ∧
      found.byEnding = false ∧ (found.exact = true ∨ f.isVirtual p = false) :=
  decideCall_certain h

/-- A certain link has one target, found by its full name and not through a generic type. -/
theorem certain_link {reach : Reach} (h : (decideLink reach).1 = .certain) :
    ∃ c, reach.classes = [c] ∧ reach.generic = false ∧ reach.byEnding = false :=
  decideLink_certain h

/-- Every answer has the number of targets, and the reason, that the check asks for. -/
theorem call_passes_the_check (p : Program) (found : Found) :
    CertaintyOk (decideCall p found).certainty (decideCall p found).targets.length
      (decideCall p found).reason.isSome :=
  decideCall_ok p found

/-! ## 3. Guesses are complete, by canopy's rule -/

/-- A guessed virtual call lists the methods its name led to, and every method in a class below
that has the same name, number of parameters and suffix. It lists nothing else. -/
theorem virtual_guess {p : Program} {found : Found}
    (h : (decideCall p found).reason = some .virtual) (id : Nat) :
    id ∈ (decideCall p found).targets ↔
      ∃ f ∈ p.functions, f.id = id ∧
        (id ∈ found.functions ∨
          (∃ base ∈ p.functions, base.id ∈ found.functions ∧ f.overrides base) ∧
          ∃ top ∈ found.receivers, ∃ c ∈ f.owner, Below p.classes top c ∧ c ≠ top) := by
  rw [decideCall_virtual h, List.mem_append]
  simp only [List.mem_map, mem_named, mem_instead]
  constructor
  · rintro (⟨f, ⟨hf, hid⟩, rfl⟩ | ⟨f, ⟨hf, _, ⟨base, ⟨hb, hbid⟩, same⟩, rest⟩, rfl⟩)
    · exact ⟨f, hf, rfl, .inl hid⟩
    · exact ⟨f, hf, rfl, .inr ⟨⟨base, hb, hbid, same⟩, rest⟩⟩
  · rintro ⟨f, hf, rfl, here | ⟨⟨base, hb, hbid, same⟩, rest⟩⟩
    · exact .inl ⟨f, ⟨hf, here⟩, rfl⟩
    · by_cases hid : f.id ∈ found.functions
      · exact .inl ⟨f, ⟨hf, hid⟩, rfl⟩
      · exact .inr ⟨f, ⟨hf, hid, ⟨base, ⟨hb, hbid⟩, same⟩, rest⟩, rfl⟩

/-- No target is listed twice. -/
theorem targets_listed_once {p : Program} {found : Found}
    (ids : InOrder (p.functions.map (·.id))) : (decideCall p found).targets.Nodup :=
  decideCall_nodup ids

/-! ## 4. Saved places survive -/

/-- A scan moves no box. Even a gone item's box stays where it was. -/
theorem scan_moves_nothing (view : View) (exist matching : List Nat) (id : Nat) :
    placeOf (openView view exist matching).places id = placeOf view.places id := rfl

/-- Saving keeps the place of every box that's still shown. -/
theorem save_keeps_places (view : View) (matching : List Nat) {shown : List Nat} {id : Nat}
    (h : id ∈ shown) :
    placeOf (saveView view matching shown).places id = placeOf view.places id :=
  placeOf_filter (keep := fun id => shown.contains id) (by simpa using h)

section Rename
variable {exist : List Nat} {moves : List Move} {view after : View}

/-- Accepting a rename gives each new item the old one's place, even if it had its own. -/
theorem rename_old_place_wins (h : acceptRename exist moves view = some after)
    {move : Move} (hm : move ∈ moves) (has : (placeOf view.places move.old).isSome) :
    placeOf after.places move.new = placeOf view.places move.old := by
  obtain ⟨ok, places, _⟩ := acceptRename_some h
  exact places ▸ movePlaces_old_wins ok hm has

/-- If the old one had no place, the new one stays where it is. -/
theorem rename_without_old_place (h : acceptRename exist moves view = some after)
    {move : Move} (hm : move ∈ moves) (hasNot : placeOf view.places move.old = none) :
    placeOf after.places move.new = placeOf view.places move.new := by
  obtain ⟨ok, places, _⟩ := acceptRename_some h
  exact places ▸ movePlaces_new_keeps ok hm hasNot

/-- It moves nothing else. -/
theorem rename_moves_nothing_else (h : acceptRename exist moves view = some after) {id : Nat}
    (notOld : id ∉ moves.map (·.old)) (notNew : id ∉ moves.map (·.new)) :
    placeOf after.places id = placeOf view.places id := by
  obtain ⟨ok, places, _⟩ := acceptRename_some h
  exact places ▸ movePlaces_others_stay ok notOld notNew

/-- The old one is gone from the view, and so is its mark. -/
theorem rename_forgets_the_old (h : acceptRename exist moves view = some after)
    {move : Move} (hm : move ∈ moves) :
    placeOf after.places move.old = none ∧ move.old ∉ after.known := by
  obtain ⟨ok, places, known, _⟩ := acceptRename_some h
  refine ⟨places ▸ movePlaces_old_leaves ok hm, ?_⟩
  rw [known, List.mem_eraseDups, List.mem_map]
  rintro ⟨id, _, same⟩
  exact moved_ne_old ok hm id same

end Rename

/-- Canopy only suggests a rename if more than half the members match, and never offers one
class twice. -/
theorem suggestions_are_likely (pairs : List Pair) :
    (∀ pair ∈ suggestRenames pairs, pair ∈ pairs ∧ pair.of < 2 * pair.shared) ∧
      (suggestRenames pairs).Pairwise fun a b => a.old ≠ b.old ∧ a.new ≠ b.new := by
  refine ⟨fun pair h => ?_, takeFree_apart .nil⟩
  have := (takeFree_mem h).resolve_left (by simp)
  simpa [Pair.fits] using this

/-! ## 5. Marks are right -/

/-- New means that it matches the filters now and didn't when you saved. -/
theorem new_mark (view : View) (exist matching : List Nat) (id : Nat) :
    id ∈ (openView view exist matching).new ↔ id ∈ matching ∧ id ∉ view.known := by
  simp [openView]

/-- Gone means that it was there when you saved and isn't now. -/
theorem gone_mark (view : View) (exist matching : List Nat) (id : Nat) :
    id ∈ (openView view exist matching).gone ↔ id ∈ view.known ∧ id ∉ exist := by
  simp [openView]

/-- Saving again clears the marks. -/
theorem save_clears_marks (view : View) (shown : List Nat) {exist matching : List Nat}
    (h : ∀ id ∈ matching, id ∈ exist) :
    (openView (saveView view matching shown) exist matching).new = [] ∧
      (openView (saveView view matching shown) exist matching).gone = [] := by
  simpa [openView, saveView] using h

/-! ## 6. No crash and no endless loop

Lean only accepts a function that always ends with an answer, so this holds for everything in
the model. For the Rust it's part of each proof in `verify/`.

## The name lookup

It's compared with the Rust, not proven. These only show that the model isn't nonsense.
-/

/-- A name is never made up: whatever the search finds is in the table. -/
theorem lookup_finds_what_exists {names : Names} {lookup : Name → Option α}
    {candidates : List Name} {x : α} (h : find names lookup candidates = some x) :
    ∃ full, lookup full = some x :=
  find_real h

/-- The first candidate wins if it exists. -/
theorem lookup_prefers_the_first {names : Names} {lookup : Name → Option α} {name : Name}
    {rest : List Name} {x : α} (h : lookup name = some x) :
    find names lookup (name :: rest) = some x :=
  find_first h

/-- Every method found has the name that was asked for. -/
theorem methods_have_the_name {p : Program} {isTrait : Nat → Bool} {name steps : Nat}
    {level seen : List Nat} {id : Nat}
    (h : id ∈ methodsNamed p isTrait name steps level seen) :
    ∃ f ∈ p.functions, f.id = id ∧ f.name = name :=
  methodsNamed_named h

end Venation
