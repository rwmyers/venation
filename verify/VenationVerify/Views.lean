import Venation.Theorems
import VenationVerify.Calls

/-!
# `core/src/views.rs` does what `lean/Venation/Views.lean` says

The caller numbers the ids, so each one is below `count`. If one isn't, the Rust answers `None`.
-/

open Aeneas Aeneas.Std Result
open VenationCore

namespace VenationVerify

/-! ## Reading the Rust values as the model's -/

def placeOf (place : views.Place) : Venation.Place := ⟨place.item.val, place.row.val⟩

def placesOf (places : alloc.vec.Vec views.Place) : List Venation.Place := places.val.map placeOf

def viewOf (view : views.View) : Venation.View where
  known := positionsOf view.known
  hidden := positionsOf view.hidden
  places := placesOf view.places

def moveOf (move : views.Move) : Venation.Move := ⟨move.old.val, move.new.val⟩

def movesOf (moves : alloc.vec.Vec views.Move) : List Venation.Move := moves.val.map moveOf

def pairOf (pair : views.Pair) : Venation.Pair where
  old := pair.old.val
  new := pair.new.val
  shared := pair.shared.val
  before := pair.before.val
  after := pair.after.val
  sameTitle := pair.same_title

def pairsOf (pairs : alloc.vec.Vec views.Pair) : List Venation.Pair := pairs.val.map pairOf

/-! ## Marks -/

/-- Every id is below `count`. -/
def Below (ids : List Nat) (count : Nat) : Prop := ∀ id ∈ ids, id < count

instance (ids : List Nat) (count : Nat) : Decidable (Below ids count) :=
  inferInstanceAs (Decidable (∀ id ∈ ids, id < count))

theorem all_below_loop_spec (ids : alloc.vec.Vec Usize) (count i : Usize) :
    views.all_below_loop ids count i ⦃ b =>
      b = true ↔ Below ((positionsOf ids).drop i.val) count.val ⦄ := by
  unfold views.all_below_loop Below
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [positionsOf_drop (by scalar_tac)]
    step as ⟨id, hid⟩
    rw [← hid]
    split
    · rename_i out
      have : ¬ id.val < count.val := by scalar_tac
      simp [this]
    · rename_i in_
      have : id.val < count.val := by scalar_tac
      step as ⟨next, hnext⟩
      apply WP.spec_mono (all_below_loop_spec ids count next)
      intro r hr
      rw [hr, hnext]
      simp [Below, this]
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by ids.val.length - i.val
decreasing_by scalar_decr_tac

theorem all_below_spec (ids : alloc.vec.Vec Usize) (count : Usize) :
    views.all_below ids count ⦃ b => b = true ↔ Below (positionsOf ids) count.val ⦄ := by
  have answer := all_below_loop_spec ids count 0#usize
  rw [zero_val, List.drop_zero] at answer
  exact answer

/-- There's room for `count` marks, and exactly these ids have one. -/
def Marks (marked : alloc.vec.Vec Bool) (count : Nat) (ids : List Nat) : Prop :=
  marked.val.length = count ∧ ∀ id, Marked marked id ↔ id ∈ ids

theorem Marks.set {marked after : alloc.vec.Vec Bool} {count id : Nat} {ids : List Nat}
    (marks : Marks marked count ids) (h : id < count) (now : after.val = marked.val.set id true) :
    Marks after count (id :: ids) := by
  obtain ⟨length, all⟩ := marks
  refine ⟨by simp [now, length], fun other => ?_⟩
  have := all other
  simp only [Marked, now, List.getElem?_set, List.mem_cons] at this ⊢
  split
  · rename_i same
    subst same
    rw [length, ite_eq_left h]
    simp
  · rename_i differs
    rw [this]
    simp [Ne.symm differs]

theorem none_marked_spec (count : Usize) :
    calls.none_marked count ⦃ marked => Marks marked count.val [] ⦄ := by
  unfold calls.none_marked
  apply WP.spec_mono (none_marked_loop_spec count _ 0#usize (by simp) (by simp))
  intro marked hmarked
  refine ⟨by simp [hmarked], fun id => ?_⟩
  simp [Marked, hmarked, List.getElem?_replicate]

theorem mark_loop_spec (ids : alloc.vec.Vec Usize) (marked : alloc.vec.Vec Bool) (i : Usize)
    (count : Nat) (before : List Nat) (marks : Marks marked count before)
    (below : Below (positionsOf ids) count) :
    views.mark_loop ids marked i ⦃ r => r.val.length = count ∧
      ∀ id, Marked r id ↔ id ∈ before ∨ id ∈ (positionsOf ids).drop i.val ⦄ := by
  unfold views.mark_loop
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · have hi : i.val < ids.val.length := by scalar_tac
    rw [positionsOf_drop hi]
    step as ⟨id, hid⟩
    have hlt : id.val < count :=
      below _ (List.mem_map.mpr ⟨id, hid ▸ List.getElem_mem hi, rfl⟩)
    have : id.val < marked.val.length := by rw [marks.1]; exact hlt
    step as ⟨was_, back, hwas, hback⟩
    step as ⟨next, hnext⟩
    apply WP.spec_mono (mark_loop_spec ids (back true) next count _
      (marks.set (after := back true) hlt (by simp [hback])) below)
    rintro r ⟨length, all⟩
    refine ⟨length, fun other => ?_⟩
    rw [all, hnext, hid]
    simp only [List.mem_cons]
    tauto
  · rw [positionsOf_done (by scalar_tac)]
    simpa [Marks] using marks
termination_by ids.val.length - i.val
decreasing_by scalar_decr_tac

theorem mark_spec (count : Usize) (ids : alloc.vec.Vec Usize)
    (below : Below (positionsOf ids) count.val) :
    views.mark count ids ⦃ marked => Marks marked count.val (positionsOf ids) ⦄ := by
  unfold views.mark
  apply WP.spec_bind (none_marked_spec count)
  intro marked marks
  apply WP.spec_mono (mark_loop_spec ids marked 0#usize count.val [] marks below)
  rintro r ⟨length, all⟩
  exact ⟨length, fun id => by simpa using all id⟩

/-- Asking whether an id is marked asks whether it's in the list. -/
theorem is_in_spec {marked : alloc.vec.Vec Bool} {count : Nat} {ids : List Nat}
    (marks : Marks marked count ids) (id : Usize) :
    calls.is_marked marked id ⦃ b => b = ids.contains id.val ⦄ := by
  apply WP.spec_mono (is_marked_spec marked id)
  intro b hb
  rw [Bool.eq_iff_iff, hb, marks.2]
  simp

/-! ## Opening and saving -/

theorem without_loop_spec (ids out : alloc.vec.Vec Usize) (marked : alloc.vec.Vec Bool)
    (i : Usize) (count : Nat) (those : List Nat) (marks : Marks marked count those)
    (room : out.val.length ≤ i.val) :
    views.without_loop ids marked out i ⦃ r => positionsOf r =
      positionsOf out ++ ((positionsOf ids).drop i.val).filter (!those.contains ·) ⦄ := by
  unfold views.without_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < ids.val.length := by scalar_tac
    rw [positionsOf_drop hi]
    step as ⟨id, hid⟩
    rw [← hid]
    apply WP.spec_bind (is_in_spec marks id)
    intro b hb
    rw [List.filter_cons, ← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨out', hout'⟩
      step as ⟨next, hnext⟩
      apply WP.spec_mono (without_loop_spec ids out' marked next count those marks
        (by simp [hout']; omega))
      intro r hr
      rw [hr, hnext]
      simp [positionsOf, hout']
    · simp only [ite_true]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (without_loop_spec ids out marked next count those marks (by omega))
      intro r hr
      rw [hr, hnext]
      simp
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by ids.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem without_spec {ids : alloc.vec.Vec Usize} {marked : alloc.vec.Vec Bool} {count : Nat}
    {those : List Nat} (marks : Marks marked count those) :
    views.without ids marked ⦃ r =>
      positionsOf r = (positionsOf ids).filter (!those.contains ·) ⦄ := by
  have answer := without_loop_spec ids (alloc.vec.Vec.new Usize) marked 0#usize count those marks
    (by simp)
  rw [zero_val, List.drop_zero] at answer
  simpa [positionsOf] using answer

/-- If every id is below `count`, the Rust gives the model's marks. Otherwise it gives nothing. -/
theorem open_view_spec (count : Usize) (view : views.View) (exist matching : alloc.vec.Vec Usize) :
    views.open_view count view exist matching ⦃ r =>
      if Below (positionsOf view.known) count.val ∧ Below (positionsOf exist) count.val ∧
          Below (positionsOf matching) count.val then
        ∃ opened, r = some opened ∧
          (⟨placesOf view.places, positionsOf opened.new, positionsOf opened.gone⟩ :
              Venation.Opened) =
            Venation.openView (viewOf view) (positionsOf exist) (positionsOf matching)
      else r = none ⦄ := by
  unfold views.open_view
  apply WP.spec_bind (all_below_spec view.known count)
  intro a ha
  cases a
  · have : ¬ Below (positionsOf view.known) count.val := fun h => by simpa using ha.mpr h
    simp [this]
  simp only [ite_true]
  have ha := ha.mp rfl
  apply WP.spec_bind (all_below_spec exist count)
  intro b hb
  cases b
  · have : ¬ Below (positionsOf exist) count.val := fun h => by simpa using hb.mpr h
    simp [this]
  simp only [ite_true]
  have hb := hb.mp rfl
  apply WP.spec_bind (all_below_spec matching count)
  intro c hc
  cases c
  · have : ¬ Below (positionsOf matching) count.val := fun h => by simpa using hc.mpr h
    simp [this]
  simp only [ite_true]
  have hc := hc.mp rfl
  apply WP.spec_bind (mark_spec count view.known ha)
  intro known hknown
  apply WP.spec_bind (mark_spec count exist hb)
  intro existing hexisting
  apply WP.spec_bind (without_spec hknown)
  intro new hnew
  apply WP.spec_bind (without_spec hexisting)
  intro gone hgone
  simp [ha, hb, hc, hnew, hgone, Venation.openView, viewOf]

theorem placesOf_drop {places : alloc.vec.Vec views.Place} {i : Nat}
    (h : i < places.val.length) :
    (placesOf places).drop i = placeOf places.val[i] :: (placesOf places).drop (i + 1) :=
  map_drop h

theorem placesOf_done {places : alloc.vec.Vec views.Place} {i : Nat}
    (h : places.val.length ≤ i) : (placesOf places).drop i = [] :=
  map_done h

theorem places_of_loop_spec (places out : alloc.vec.Vec views.Place) (marked : alloc.vec.Vec Bool)
    (i : Usize) (count : Nat) (those : List Nat) (marks : Marks marked count those)
    (room : out.val.length ≤ i.val) :
    views.places_of_loop places marked out i ⦃ r => placesOf r =
      placesOf out ++ ((placesOf places).drop i.val).filter (those.contains ·.item) ⦄ := by
  unfold views.places_of_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < places.val.length := by scalar_tac
    rw [placesOf_drop hi]
    step as ⟨place, hplace⟩
    rw [← hplace]
    apply WP.spec_bind (is_in_spec marks place.item)
    intro b hb
    rw [List.filter_cons, show (placeOf place).item = place.item.val from rfl, ← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (places_of_loop_spec places out marked next count those marks (by omega))
      intro r hr
      rw [hr, hnext]
    · simp only [ite_true]
      step as ⟨out', hout'⟩
      step as ⟨next, hnext⟩
      apply WP.spec_mono (places_of_loop_spec places out' marked next count those marks
        (by simp [hout']; omega))
      intro r hr
      rw [hr, hnext]
      simp [placesOf, hout']
  · rw [placesOf_done (by scalar_tac)]
    simp
termination_by places.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem save_view_spec (count : Usize) (view : views.View) (matching shown : alloc.vec.Vec Usize) :
    views.save_view count view matching shown ⦃ r =>
      if Below (positionsOf shown) count.val then
        r.map viewOf =
          some (Venation.saveView (viewOf view) (positionsOf matching) (positionsOf shown))
      else r = none ⦄ := by
  unfold views.save_view
  apply WP.spec_bind (all_below_spec shown count)
  intro a ha
  cases a
  · have : ¬ Below (positionsOf shown) count.val := fun h => by simpa using ha.mpr h
    simp [this]
  simp only [ite_true]
  have ha := ha.mp rfl
  apply WP.spec_bind (mark_spec count shown ha)
  intro marked marks
  have answer := places_of_loop_spec view.places (alloc.vec.Vec.new views.Place) marked 0#usize
    _ _ marks (by simp)
  rw [zero_val, List.drop_zero] at answer
  apply WP.spec_bind answer
  intro places hplaces
  have empty : placesOf (alloc.vec.Vec.new views.Place) = [] := by simp [placesOf]
  rw [empty, List.nil_append] at hplaces
  simp [ha, hplaces, Venation.saveView, viewOf]

/-! ## Accepting a rename -/

theorem movesOf_drop {moves : alloc.vec.Vec views.Move} {i : Nat} (h : i < moves.val.length) :
    (movesOf moves).drop i = moveOf moves.val[i] :: (movesOf moves).drop (i + 1) :=
  map_drop h

theorem movesOf_done {moves : alloc.vec.Vec views.Move} {i : Nat} (h : moves.val.length ≤ i) :
    (movesOf moves).drop i = [] :=
  map_done h

theorem old_ones_loop_spec (moves : alloc.vec.Vec views.Move) (out : alloc.vec.Vec Usize)
    (i : Usize) (room : out.val.length ≤ i.val) :
    views.old_ones_loop moves out i ⦃ r => positionsOf r =
      positionsOf out ++ ((movesOf moves).drop i.val).map (·.old) ⦄ := by
  unfold views.old_ones_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < moves.val.length := by scalar_tac
    rw [movesOf_drop hi]
    step as ⟨move, hmove⟩
    rw [← hmove]
    step as ⟨out', hout'⟩
    step as ⟨next, hnext⟩
    apply WP.spec_mono (old_ones_loop_spec moves out' next (by simp [hout']; omega))
    intro r hr
    rw [hr, hnext]
    simp [positionsOf, hout', moveOf]
  · rw [movesOf_done (by scalar_tac)]
    simp
termination_by moves.val.length - i.val
decreasing_by scalar_decr_tac

theorem new_ones_loop_spec (moves : alloc.vec.Vec views.Move) (out : alloc.vec.Vec Usize)
    (i : Usize) (room : out.val.length ≤ i.val) :
    views.new_ones_loop moves out i ⦃ r => positionsOf r =
      positionsOf out ++ ((movesOf moves).drop i.val).map (·.new) ⦄ := by
  unfold views.new_ones_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < moves.val.length := by scalar_tac
    rw [movesOf_drop hi]
    step as ⟨move, hmove⟩
    rw [← hmove]
    step as ⟨out', hout'⟩
    step as ⟨next, hnext⟩
    apply WP.spec_mono (new_ones_loop_spec moves out' next (by simp [hout']; omega))
    intro r hr
    rw [hr, hnext]
    simp [positionsOf, hout', moveOf]
  · rw [movesOf_done (by scalar_tac)]
    simp
termination_by moves.val.length - i.val
decreasing_by scalar_decr_tac

theorem items_of_loop_spec (places : alloc.vec.Vec views.Place) (out : alloc.vec.Vec Usize)
    (i : Usize) (room : out.val.length ≤ i.val) :
    views.items_of_loop places out i ⦃ r => positionsOf r =
      positionsOf out ++ ((placesOf places).drop i.val).map (·.item) ⦄ := by
  unfold views.items_of_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < places.val.length := by scalar_tac
    rw [placesOf_drop hi]
    step as ⟨place, hplace⟩
    rw [← hplace]
    step as ⟨out', hout'⟩
    step as ⟨next, hnext⟩
    apply WP.spec_mono (items_of_loop_spec places out' next (by simp [hout']; omega))
    intro r hr
    rw [hr, hnext]
    simp [positionsOf, hout', placeOf]
  · rw [placesOf_done (by scalar_tac)]
    simp
termination_by places.val.length - i.val
decreasing_by scalar_decr_tac

theorem nothing_yet : positionsOf (alloc.vec.Vec.new Usize) = [] := by simp [positionsOf]

theorem old_ones_spec (moves : alloc.vec.Vec views.Move) :
    views.old_ones moves ⦃ r => positionsOf r = (movesOf moves).map (·.old) ⦄ := by
  have answer := old_ones_loop_spec moves (alloc.vec.Vec.new Usize) 0#usize (by simp)
  rwa [zero_val, List.drop_zero, nothing_yet] at answer

theorem new_ones_spec (moves : alloc.vec.Vec views.Move) :
    views.new_ones moves ⦃ r => positionsOf r = (movesOf moves).map (·.new) ⦄ := by
  have answer := new_ones_loop_spec moves (alloc.vec.Vec.new Usize) 0#usize (by simp)
  rwa [zero_val, List.drop_zero, nothing_yet] at answer

theorem items_of_spec (places : alloc.vec.Vec views.Place) :
    views.items_of places ⦃ r => positionsOf r = (placesOf places).map (·.item) ⦄ := by
  have answer := items_of_loop_spec places (alloc.vec.Vec.new Usize) 0#usize (by simp)
  rwa [zero_val, List.drop_zero, nothing_yet] at answer

theorem any_marked_loop_spec (ids : alloc.vec.Vec Usize) (marked : alloc.vec.Vec Bool)
    (i : Usize) (count : Nat) (those : List Nat) (marks : Marks marked count those) :
    views.any_marked_loop ids marked i ⦃ b =>
      b = ((positionsOf ids).drop i.val).any those.contains ⦄ := by
  unfold views.any_marked_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < ids.val.length := by scalar_tac
    rw [positionsOf_drop hi, List.any_cons]
    step as ⟨id, hid⟩
    rw [← hid]
    apply WP.spec_bind (is_in_spec marks id)
    intro b hb
    rw [← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (any_marked_loop_spec ids marked next count those marks)
      intro r hr
      simp [hr, hnext]
    · simp
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by ids.val.length - i.val
decreasing_by scalar_decr_tac

theorem any_marked_spec {ids : alloc.vec.Vec Usize} {marked : alloc.vec.Vec Bool} {count : Nat}
    {those : List Nat} (marks : Marks marked count those) :
    views.any_marked ids marked ⦃ b => b = true ↔ ∃ id ∈ positionsOf ids, id ∈ those ⦄ := by
  have answer := any_marked_loop_spec ids marked 0#usize count those marks
  rw [zero_val, List.drop_zero] at answer
  apply WP.spec_mono answer
  intro b hb
  simp [hb]

/-! ### Without repeats -/

theorem once_loop_spec (ids out : alloc.vec.Vec Usize) (seen : alloc.vec.Vec Bool) (i : Usize)
    (count : Nat) (before : List Nat) (marks : Marks seen count before)
    (below : Below (positionsOf ids) count) (room : out.val.length ≤ i.val) :
    views.once_loop ids seen out i ⦃ r => positionsOf r = positionsOf out ++
      (((positionsOf ids).drop i.val).filter (!before.contains ·)).eraseDups ⦄ := by
  unfold views.once_loop
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · have hi : i.val < ids.val.length := by scalar_tac
    rw [positionsOf_drop hi]
    step as ⟨id, hid⟩
    have hlt : id.val < count :=
      below _ (List.mem_map.mpr ⟨id, hid ▸ List.getElem_mem hi, rfl⟩)
    have : id.val < seen.val.length := by rw [marks.1]; exact hlt
    rw [← hid]
    apply WP.spec_bind (is_in_spec marks id)
    intro b hb
    rw [List.filter_cons, ← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨old, hold, hback⟩
      obtain ⟨was_, back⟩ := old
      simp only at hold hback
      step as ⟨out', hout'⟩
      step as ⟨next, hnext⟩
      apply WP.spec_mono (once_loop_spec ids out' (back true) next count _
        (marks.set (after := back true) hlt (by simp [hback])) below
        (by simp [hout']; omega))
      intro r hr
      rw [hr, hnext]
      simp only [Bool.not_false, ite_true, List.eraseDups_cons, List.filter_filter]
      simp only [positionsOf, hout', List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      congr 4
      funext x
      simp only [List.contains_cons, Bool.not_or]
    · simp only [ite_true]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (once_loop_spec ids out seen next count before marks below (by omega))
      intro r hr
      rw [hr, hnext]
      simp
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by ids.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem once_spec (count : Usize) (ids : alloc.vec.Vec Usize)
    (below : Below (positionsOf ids) count.val) :
    views.once count ids ⦃ r => positionsOf r = (positionsOf ids).eraseDups ⦄ := by
  unfold views.once
  apply WP.spec_bind (none_marked_spec count)
  intro seen marks
  apply WP.spec_mono (once_loop_spec ids (alloc.vec.Vec.new Usize) seen 0#usize count.val [] marks
    below (by simp))
  intro r hr
  rw [hr, nothing_yet, zero_val, List.drop_zero]
  simp

theorem eraseDups_length_le (l : List Nat) : l.eraseDups.length ≤ l.length := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons]
    have := eraseDups_length_le (l.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) l
    simp only [List.length_cons]
    omega
termination_by l.length
decreasing_by
  have := List.length_filter_le (fun b => !b == a) l
  simp only [List.length_cons]
  omega

/-- Nothing repeats exactly if none get dropped. -/
theorem eraseDups_length {l : List Nat} : l.eraseDups.length = l.length ↔ l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.eraseDups_cons, List.nodup_cons, ← ih]
    have few := eraseDups_length_le (l.filter fun b => !b == a)
    by_cases h : a ∈ l
    · have : (l.filter fun b => !b == a).length < l.length := by
        rw [List.length_filter_lt_length_iff_exists]
        exact ⟨a, h, by simp⟩
      simp only [List.length_cons, h, not_true_eq_false, false_and, iff_false]
      omega
    · have same : (l.filter fun b => !b == a) = l := by
        rw [List.filter_eq_self]
        intro b hb
        have : b ≠ a := fun eq => h (eq ▸ hb)
        simpa using this
      simp [same, h]

theorem positionsOf_length (list : alloc.vec.Vec Usize) :
    (positionsOf list).length = list.val.length := by simp [positionsOf]

theorem moves_ok_spec (count : Usize) (exist old new : alloc.vec.Vec Usize)
    (moves : List Venation.Move) (hold : positionsOf old = moves.map (·.old))
    (hnew : positionsOf new = moves.map (·.new)) (belowExist : Below (positionsOf exist) count.val)
    (belowOld : Below (positionsOf old) count.val) (belowNew : Below (positionsOf new) count.val) :
    views.moves_ok count exist old new ⦃ b =>
      b = true ↔ Venation.MovesOk (positionsOf exist) moves ⦄ := by
  unfold views.moves_ok
  apply WP.spec_bind (mark_spec count exist belowExist)
  intro existing hexisting
  apply WP.spec_bind (any_marked_spec hexisting)
  intro a ha
  cases a
  swap
  · obtain ⟨id, isOld, isThere⟩ := ha.mp rfl
    simp only [ite_true, WP.spec_ok, Bool.false_eq_true, false_iff]
    intro ok
    obtain ⟨move, hm, rfl⟩ := List.mem_map.mp (hold ▸ isOld)
    exact ok.gone move hm isThere
  simp only [Bool.false_eq_true, ite_false, false_iff] at ha ⊢
  apply WP.spec_bind (once_spec count old belowOld)
  intro old' hold'
  have oldOnce : old'.val.length = old.val.length ↔ (moves.map (·.old)).Nodup := by
    rw [← hold, ← eraseDups_length, ← hold', positionsOf_length, positionsOf_length]
  split
  · rename_i differs
    have : ¬ old'.val.length = old.val.length := by scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun ok => this (oldOnce.mpr ok.oldOnce)
  rename_i same
  simp only [bne_iff_ne, ne_eq, not_not] at same
  have oldOnce := oldOnce.mp (by scalar_tac)
  apply WP.spec_bind (once_spec count new belowNew)
  intro new' hnew'
  have newOnce : new'.val.length = new.val.length ↔ (moves.map (·.new)).Nodup := by
    rw [← hnew, ← eraseDups_length, ← hnew', positionsOf_length, positionsOf_length]
  split
  · rename_i differs
    have : ¬ new'.val.length = new.val.length := by scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun ok => this (newOnce.mpr ok.newOnce)
  rename_i same
  simp only [bne_iff_ne, ne_eq, not_not] at same
  have newOnce := newOnce.mp (by scalar_tac)
  apply WP.spec_bind (mark_spec count old belowOld)
  intro going hgoing
  apply WP.spec_bind (any_marked_spec hgoing)
  intro b hb
  rw [hnew, hold] at hb
  simp only [WP.spec_ok, decide_eq_true_eq, hb]
  constructor
  · intro apart
    refine ⟨fun move hm there => ha ⟨_, ?_, there⟩, oldOnce, newOnce,
      fun move hm there => apart ⟨_, List.mem_map_of_mem hm, there⟩⟩
    rw [hold]; exact List.mem_map_of_mem hm
  · rintro ok ⟨id, isNew, isOld⟩
    obtain ⟨move, hm, rfl⟩ := List.mem_map.mp isNew
    exact ok.apart move hm isOld

/-! ### New names -/

/-- The name table: each id's new name is where the id says. -/
def Table (names : alloc.vec.Vec Usize) (count : Nat) (newName : Nat → Nat) : Prop :=
  names.val.length = count ∧ ∀ id, (h : id < names.val.length) → names.val[id].val = newName id

theorem itself_loop_spec (count i : Usize) (out : alloc.vec.Vec Usize) (le : i.val ≤ count.val)
    (table : Table out i.val id) :
    views.itself_loop count out i ⦃ r => Table r count.val id ⦄ := by
  unfold views.itself_loop
  obtain ⟨length, same⟩ := table
  split
  · step as ⟨out', hout'⟩
    step as ⟨next, hnext⟩
    apply itself_loop_spec count next out' (by scalar_tac)
    refine ⟨by simp [hout', hnext, length], fun j h => ?_⟩
    simp only [hout', List.getElem_append]
    split
    · exact same j _
    · rename_i last
      simp only [hout', List.length_append, List.length_cons, List.length_nil] at h
      have : j = i.val := by omega
      simp [this]
  · have : i.val = count.val := by scalar_tac
    simp only [WP.spec_ok]
    exact this ▸ ⟨length, same⟩
termination_by count.val - i.val
decreasing_by scalar_decr_tac

theorem moved_cons (move : Venation.Move) (moves : List Venation.Move) (id : Nat) :
    Venation.moved (move :: moves) id =
      if move.old = id then move.new else Venation.moved moves id := by
  unfold Venation.moved
  by_cases h : move.old = id <;> simp [h]

theorem new_names_loop_spec (moves : alloc.vec.Vec views.Move) (names : alloc.vec.Vec Usize)
    (i : Usize) (count : Nat) (le : i.val ≤ moves.val.length)
    (below : Below ((movesOf moves).map (·.old)) count)
    (table : Table names count (Venation.moved ((movesOf moves).drop i.val))) :
    views.new_names_loop moves names i ⦃ r =>
      Table r count (Venation.moved (movesOf moves)) ⦄ := by
  unfold views.new_names_loop
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · step as ⟨before, hbefore⟩
    have hi : before.val < moves.val.length := by scalar_tac
    step as ⟨move, hmove⟩
    have hlt : move.old.val < count := by
      apply below
      rw [List.mem_map]
      exact ⟨moveOf move, List.mem_map.mpr ⟨move, hmove ▸ List.getElem_mem hi, rfl⟩, rfl⟩
    have : move.old.val < names.val.length := by rw [table.1]; exact hlt
    step as ⟨was_, back, hwas, hback⟩
    apply new_names_loop_spec moves (back move.new) before count (by omega) below
    refine ⟨by simp [hback, table.1], fun id h => ?_⟩
    have next : before.val + 1 = i.val := by scalar_tac
    have hid : id < names.val.length := by simpa [hback] using h
    rw [movesOf_drop hi, moved_cons, ← hmove, next, ← table.2 id hid]
    simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem_set, moveOf]
    split <;> (rename_i h; simp [h])
  · have : i.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    rwa [this, List.drop_zero] at table
termination_by i.val
decreasing_by scalar_decr_tac

theorem new_names_spec (count : Usize) (moves : alloc.vec.Vec views.Move)
    (below : Below ((movesOf moves).map (·.old)) count.val) :
    views.new_names count moves ⦃ r =>
      Table r count.val (Venation.moved (movesOf moves)) ⦄ := by
  unfold views.new_names
  apply WP.spec_bind (itself_loop_spec count 0#usize _ (by simp) ⟨by simp, by simp⟩)
  intro names table
  apply new_names_loop_spec moves names _ count.val (by simp) below
  have none_ : (movesOf moves).drop (alloc.vec.Vec.len moves).val = [] :=
    movesOf_done (by simp)
  rw [none_]
  exact ⟨table.1, fun id h => by simpa [Venation.moved] using table.2 id h⟩

theorem renamed_loop_spec (ids names out : alloc.vec.Vec Usize) (i : Usize) (count : Nat)
    (newName : Nat → Nat) (table : Table names count newName) (below : Below (positionsOf ids) count)
    (room : out.val.length ≤ i.val) :
    views.renamed_loop ids names out i ⦃ r => positionsOf r =
      positionsOf out ++ ((positionsOf ids).drop i.val).map newName ⦄ := by
  unfold views.renamed_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < ids.val.length := by scalar_tac
    rw [positionsOf_drop hi]
    step as ⟨id, hid⟩
    have hlt : id.val < names.val.length := by
      rw [table.1]
      exact below _ (List.mem_map.mpr ⟨id, hid ▸ List.getElem_mem hi, rfl⟩)
    rw [← hid]
    step as ⟨new, hnew⟩
    step as ⟨out', hout'⟩
    step as ⟨next, hnext⟩
    apply WP.spec_mono (renamed_loop_spec ids names out' next count newName table below
      (by simp [hout']; omega))
    intro r hr
    rw [hr, hnext]
    simp [positionsOf, hout', hnew, table.2 _ hlt]
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by ids.val.length - i.val
decreasing_by scalar_decr_tac

theorem renamed_spec {ids names : alloc.vec.Vec Usize} {count : Nat} {newName : Nat → Nat}
    (table : Table names count newName) (below : Below (positionsOf ids) count) :
    views.renamed ids names ⦃ r => positionsOf r = (positionsOf ids).map newName ⦄ := by
  have answer := renamed_loop_spec ids names (alloc.vec.Vec.new Usize) 0#usize count newName table below
    (by simp)
  rwa [zero_val, List.drop_zero, nothing_yet] at answer

/-- New names are below `count` too. -/
theorem moved_below {moves : List Venation.Move} {count : Nat} {ids : List Nat}
    (belowNew : Below (moves.map (·.new)) count) (below : Below ids count) :
    Below (ids.map (Venation.moved moves)) count := by
  intro id h
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp h
  induction moves with
  | nil => exact below old hold
  | cons move moves ih =>
    rw [moved_cons]
    split
    · exact belowNew _ (by simp)
    · exact ih (fun x hx => belowNew x (by
        rw [List.map_cons]; exact List.mem_cons_of_mem _ hx)) (List.mem_map_of_mem hold)

/-! ### Places -/

theorem taken_loop_spec (moves : alloc.vec.Vec views.Move) (placed : alloc.vec.Vec Bool)
    (out : alloc.vec.Vec Usize) (i : Usize) (count : Nat) (items : List Nat)
    (marks : Marks placed count items) (room : out.val.length ≤ i.val) :
    views.taken_loop moves placed out i ⦃ r => positionsOf r = positionsOf out ++
      (((movesOf moves).drop i.val).filter (items.contains ·.old)).map (·.new) ⦄ := by
  unfold views.taken_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < moves.val.length := by scalar_tac
    rw [movesOf_drop hi]
    step as ⟨move, hmove⟩
    rw [← hmove]
    apply WP.spec_bind (is_in_spec marks move.old)
    intro b hb
    rw [List.filter_cons, show (moveOf move).old = move.old.val from rfl, ← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (taken_loop_spec moves placed out next count items marks (by omega))
      intro r hr
      rw [hr, hnext]
    · simp only [ite_true]
      step as ⟨out', hout'⟩
      step as ⟨next, hnext⟩
      apply WP.spec_mono (taken_loop_spec moves placed out' next count items marks
        (by simp [hout']; omega))
      intro r hr
      rw [hr, hnext]
      simp [positionsOf, hout', moveOf]
  · rw [movesOf_done (by scalar_tac)]
    simp
termination_by moves.val.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- The marked ids are those that an old place is on its way to. -/
theorem taken_spec {moves : alloc.vec.Vec views.Move} {placed : alloc.vec.Vec Bool} {count : Nat}
    {places : List Venation.Place} (marks : Marks placed count (places.map (·.item))) :
    views.taken moves placed ⦃ r => (∀ id ∈ positionsOf r, id ∈ (movesOf moves).map (·.new)) ∧
      ∀ id, id ∈ positionsOf r ↔ Venation.isTaken (movesOf moves) places id = true ⦄ := by
  have answer := taken_loop_spec moves placed (alloc.vec.Vec.new Usize) 0#usize count _ marks
    (by simp)
  rw [zero_val, List.drop_zero, nothing_yet, List.nil_append] at answer
  apply WP.spec_mono answer
  intro r hr
  refine ⟨fun id h => ?_, fun id => ?_⟩
  · rw [hr] at h
    obtain ⟨move, hm, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (List.mem_of_mem_filter hm)
  · rw [hr, Venation.isTaken_iff]
    have placed (old : Nat) : (Venation.placeOf places old).isSome ↔ old ∈ places.map (·.item) := by
      simp [Venation.placeOf]
    simp only [List.mem_map, List.mem_filter, List.contains_iff_mem, placed]
    constructor
    · rintro ⟨move, ⟨hm, has⟩, rfl⟩
      exact ⟨move, hm, rfl, has⟩
    · rintro ⟨move, hm, rfl, has⟩
      exact ⟨move, ⟨hm, has⟩, rfl⟩

theorem move_places_loop_spec (places out : alloc.vec.Vec views.Place)
    (taken : alloc.vec.Vec Bool) (names : alloc.vec.Vec Usize) (i : Usize) (count : Nat)
    (those : List Nat) (newName : Nat → Nat) (marks : Marks taken count those)
    (table : Table names count newName) (below : Below ((placesOf places).map (·.item)) count)
    (room : out.val.length ≤ i.val) :
    views.move_places_loop places taken names out i ⦃ r => placesOf r = placesOf out ++
      (((placesOf places).drop i.val).filter (!those.contains ·.item)).map
        fun place => { place with item := newName place.item } ⦄ := by
  unfold views.move_places_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < places.val.length := by scalar_tac
    rw [placesOf_drop hi]
    step as ⟨place, hplace⟩
    have hlt : place.item.val < names.val.length := by
      rw [table.1]
      apply below
      rw [List.mem_map]
      exact ⟨placeOf place, List.mem_map.mpr ⟨place, hplace ▸ List.getElem_mem hi, rfl⟩, rfl⟩
    rw [← hplace]
    apply WP.spec_bind (is_in_spec marks place.item)
    intro b hb
    rw [List.filter_cons, show (placeOf place).item = place.item.val from rfl, ← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨new, hnew⟩
      step as ⟨out', hout'⟩
      step as ⟨next, hnext⟩
      apply WP.spec_mono (move_places_loop_spec places out' taken names next count those newName marks
        table below (by simp [hout']; omega))
      intro r hr
      rw [hr, hnext]
      simp [placesOf, hout', placeOf, hnew, table.2 _ hlt]
    · simp only [ite_true]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (move_places_loop_spec places out taken names next count those newName marks
        table below (by omega))
      intro r hr
      rw [hr, hnext]
      simp
  · rw [placesOf_done (by scalar_tac)]
    simp
termination_by places.val.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- Every id that a rename mentions is below `count`. -/
def RenameInRange (count : Nat) (exist : List Nat) (moves : List Venation.Move)
    (view : Venation.View) : Prop :=
  Below exist count ∧ Below (moves.map (·.old)) count ∧ Below (moves.map (·.new)) count ∧
    Below view.known count ∧ Below view.hidden count ∧ Below (view.places.map (·.item)) count

instance (count : Nat) (exist : List Nat) (moves : List Venation.Move) (view : Venation.View) :
    Decidable (RenameInRange count exist moves view) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The Rust accepts a rename as the model does, if every id is below `count`. -/
theorem accept_rename_spec (count : Usize) (exist : alloc.vec.Vec Usize)
    (moves : alloc.vec.Vec views.Move) (view : views.View) :
    views.accept_rename count exist moves view ⦃ r => r.map viewOf =
      if RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) then
        Venation.acceptRename (positionsOf exist) (movesOf moves) (viewOf view)
      else none ⦄ := by
  unfold views.accept_rename
  apply WP.spec_bind (old_ones_spec moves)
  intro old hold
  apply WP.spec_bind (new_ones_spec moves)
  intro new hnew
  apply WP.spec_bind (items_of_spec view.places)
  intro items hitems
  apply WP.spec_bind (all_below_spec exist count)
  intro a ha
  cases a
  · have no : ¬ RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) :=
      fun h => by simpa using ha.mpr h.1
    simp [no]
  apply WP.spec_bind (all_below_spec old count)
  intro b hb
  cases b
  · have no : ¬ RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) :=
      fun h => by simpa using hb.mpr (hold ▸ h.2.1)
    simp [no]
  apply WP.spec_bind (all_below_spec new count)
  intro c hc
  cases c
  · have no : ¬ RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) :=
      fun h => by simpa using hc.mpr (hnew ▸ h.2.2.1)
    simp [no]
  apply WP.spec_bind (all_below_spec view.known count)
  intro d hd
  cases d
  · have no : ¬ RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) :=
      fun h => by simpa using hd.mpr h.2.2.2.1
    simp [no]
  apply WP.spec_bind (all_below_spec view.hidden count)
  intro e he
  cases e
  · have no : ¬ RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) :=
      fun h => by simpa using he.mpr h.2.2.2.2.1
    simp [no]
  apply WP.spec_bind (all_below_spec items count)
  intro f hf
  cases f
  · have no : ¬ RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) :=
      fun h => by simpa using hf.mpr (hitems ▸ h.2.2.2.2.2)
    simp [no]
  have ha := ha.mp rfl
  have hb := hb.mp rfl
  have hc := hc.mp rfl
  have hd := hd.mp rfl
  have he := he.mp rfl
  have hf := hf.mp rfl
  have yes : RenameInRange count.val (positionsOf exist) (movesOf moves) (viewOf view) :=
    ⟨ha, hold ▸ hb, hnew ▸ hc, hd, he, hitems ▸ hf⟩
  simp only [ite_true, yes]
  apply WP.spec_bind (moves_ok_spec count exist old new _ hold hnew ha hb hc)
  intro g hg
  unfold Venation.acceptRename
  cases g
  · have no : ¬ Venation.MovesOk (positionsOf exist) (movesOf moves) :=
      fun h => by simpa using hg.mpr h
    simp [no]
  have ok := hg.mp rfl
  simp only [ite_true, ok]
  apply WP.spec_bind (new_names_spec count moves (hold ▸ hb))
  intro names table
  apply WP.spec_bind (renamed_spec table hd)
  intro v hv
  apply WP.spec_bind (once_spec count v (hv ▸ moved_below (hnew ▸ hc) hd))
  intro known hknown
  apply WP.spec_bind (renamed_spec table he)
  intro v1 hv1
  apply WP.spec_bind (once_spec count v1 (hv1 ▸ moved_below (hnew ▸ hc) he))
  intro hidden hhidden
  apply WP.spec_bind (mark_spec count items hf)
  intro placed hplaced
  rw [hitems] at hplaced
  apply WP.spec_bind (taken_spec (moves := moves) hplaced)
  rintro v3 ⟨among, those⟩
  apply WP.spec_bind (mark_spec count v3 fun id h => (hnew ▸ hc) id (among id h))
  intro taken htaken
  have answer := move_places_loop_spec view.places (alloc.vec.Vec.new views.Place) taken names
    0#usize _ _ _ htaken table (hitems ▸ hf) (by simp)
  rw [zero_val, List.drop_zero] at answer
  apply WP.spec_bind answer
  intro places hplaces
  have empty : placesOf (alloc.vec.Vec.new views.Place) = [] := by simp [placesOf]
  rw [empty, List.nil_append] at hplaces
  have same (id : Nat) : (positionsOf v3).contains id =
      Venation.isTaken (movesOf moves) (placesOf view.places) id := by
    rw [Bool.eq_iff_iff, ← those id]
    simp
  simp only [WP.spec_ok, Option.map_some, viewOf, hknown, hhidden, hv, hv1, hplaces, same,
    Venation.movePlaces]

/-! ## Suggesting renames -/

theorem larger_spec (a b : U32) : views.larger a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold views.larger
  split <;> (simp only [WP.spec_ok]; scalar_tac)

theorem fits_spec (pair : views.Pair) :
    views.fits pair ⦃ b => b = (pairOf pair).fits ⦄ := by
  unfold views.fits
  apply WP.spec_bind (larger_spec pair.before pair.after)
  intro most hmost
  step as ⟨most', hmost'⟩
  step as ⟨shared, hshared⟩
  step as ⟨twice, htwice⟩
  have a : most'.val = (pairOf pair).of := by
    simp [hmost', hmost, Venation.Pair.of, pairOf]
  have b : twice.val = 2 * (pairOf pair).shared := by
    simp [htwice, hshared, pairOf]
  simp only [Venation.Pair.fits, ← a, ← b]
  rw [Bool.eq_iff_iff]
  simp

theorem comes_first_spec (a b : views.Pair) :
    views.comes_first a b ⦃ r => r = (pairOf a).before? (pairOf b) ⦄ := by
  unfold views.comes_first
  step as ⟨sharedA, hsharedA⟩
  apply WP.spec_bind (larger_spec b.before b.after)
  intro mostB hmostB
  step as ⟨mostB', hmostB'⟩
  have roomA : sharedA.val * mostB'.val ≤ U64.max := by
    have : sharedA.val ≤ U32.max := by scalar_tac
    have : mostB'.val ≤ U32.max := by scalar_tac
    calc _ ≤ U32.max * U32.max := Nat.mul_le_mul ‹_› ‹_›
      _ ≤ _ := by scalar_tac
  step as ⟨ofA, hofA⟩
  step as ⟨sharedB, hsharedB⟩
  apply WP.spec_bind (larger_spec a.before a.after)
  intro mostA hmostA
  step as ⟨mostA', hmostA'⟩
  have roomB : sharedB.val * mostA'.val ≤ U64.max := by
    have : sharedB.val ≤ U32.max := by scalar_tac
    have : mostA'.val ≤ U32.max := by scalar_tac
    calc _ ≤ U32.max * U32.max := Nat.mul_le_mul ‹_› ‹_›
      _ ≤ _ := by scalar_tac
  step as ⟨ofB, hofB⟩
  have valA : (pairOf a).shared * (pairOf b).of = ofA.val := by
    simp [hofA, hsharedA, hmostB', hmostB, Venation.Pair.of, pairOf]
  have valB : (pairOf b).shared * (pairOf a).of = ofB.val := by
    simp [hofB, hsharedB, hmostA', hmostA, Venation.Pair.of, pairOf]
  unfold Venation.Pair.before?
  rw [valA, valB]
  have numbers {ty : UScalarTy} (x y : UScalar ty) : (x != y) = true ↔ x.val ≠ y.val := by
    rw [bne_iff_ne]
    exact not_congr ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  simp only [numbers, bne_iff_ne]
  simp only [pairOf]
  split
  · simp only [WP.spec_ok]
    rw [Bool.eq_iff_iff]; simp
  · split
    · rename_i title
      simp [title]
    · rename_i title
      split
      · rename_i shared
        simp only [WP.spec_ok]
        rw [Bool.eq_iff_iff]; simp [title, shared]; exact decide_eq_true_iff.symm
      · rename_i shared
        split
        · rename_i old
          simp only [WP.spec_ok]
          rw [Bool.eq_iff_iff]; simp [title, shared, old]; exact decide_eq_true_iff.symm
        · rename_i old
          simp only [WP.spec_ok]
          rw [Bool.eq_iff_iff]; simp [title, shared, old]; exact decide_eq_true_iff.symm

theorem pairsOf_drop {pairs : alloc.vec.Vec views.Pair} {i : Nat} (h : i < pairs.val.length) :
    (pairsOf pairs).drop i = pairOf pairs.val[i] :: (pairsOf pairs).drop (i + 1) :=
  map_drop h

theorem pairsOf_done {pairs : alloc.vec.Vec views.Pair} {i : Nat} (h : pairs.val.length ≤ i) :
    (pairsOf pairs).drop i = [] :=
  map_done h

theorem pairsOf_length (pairs : alloc.vec.Vec views.Pair) :
    (pairsOf pairs).length = pairs.val.length := by simp [pairsOf]

theorem no_pairs_yet : pairsOf (alloc.vec.Vec.new views.Pair) = [] := by simp [pairsOf]

theorem likely_loop_spec (pairs out : alloc.vec.Vec views.Pair) (i : Usize)
    (room : out.val.length ≤ i.val) :
    views.likely_loop pairs out i ⦃ r => pairsOf r =
      pairsOf out ++ ((pairsOf pairs).drop i.val).filter (·.fits) ⦄ := by
  unfold views.likely_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < pairs.val.length := by scalar_tac
    rw [pairsOf_drop hi]
    step as ⟨pair, hpair⟩
    rw [← hpair]
    apply WP.spec_bind (fits_spec pair)
    intro b hb
    rw [List.filter_cons, ← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (likely_loop_spec pairs out next (by omega))
      intro r hr
      rw [hr, hnext]
    · simp only [ite_true]
      step as ⟨out', hout'⟩
      step as ⟨next, hnext⟩
      apply WP.spec_mono (likely_loop_spec pairs out' next (by simp [hout']; omega))
      intro r hr
      rw [hr, hnext]
      simp [pairsOf, hout']
  · rw [pairsOf_done (by scalar_tac)]
    simp
termination_by pairs.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem append_loop_spec (second out : alloc.vec.Vec views.Pair) (i : Usize)
    (room : out.val.length + (second.val.length - i.val) ≤ Usize.max) :
    views.append_loop second out i ⦃ r =>
      pairsOf r = pairsOf out ++ (pairsOf second).drop i.val ⦄ := by
  unfold views.append_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < second.val.length := by scalar_tac
    rw [pairsOf_drop hi]
    step as ⟨pair, hpair⟩
    rw [← hpair]
    step as ⟨out', hout'⟩
    step as ⟨next, hnext⟩
    apply WP.spec_mono (append_loop_spec second out' next (by simp [hout']; omega))
    intro r hr
    rw [hr, hnext]
    simp [pairsOf, hout']
  · rw [pairsOf_done (by scalar_tac)]
    simp
termination_by second.val.length - i.val
decreasing_by scalar_decr_tac

/-- What's out so far, with what's left of both lists merged, stays the same. -/
theorem merge_loop_spec (a b out : alloc.vec.Vec views.Pair) (i j : Usize)
    (hi : i.val ≤ a.val.length) (hj : j.val ≤ b.val.length)
    (total : a.val.length + b.val.length ≤ Usize.max) (room : out.val.length = i.val + j.val) :
    views.merge_loop a b out i j ⦃ (r : alloc.vec.Vec views.Pair × Usize × Usize) =>
      r.2.1.val ≤ a.val.length ∧ r.2.2.val ≤ b.val.length ∧
      r.1.val.length = r.2.1.val + r.2.2.val ∧
      pairsOf r.1 ++ (pairsOf a).drop r.2.1.val ++ (pairsOf b).drop r.2.2.val =
        pairsOf out ++ List.merge ((pairsOf a).drop i.val) ((pairsOf b).drop j.val)
          Venation.Pair.before? ⦄ := by
  unfold views.merge_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi' : i.val < a.val.length := by scalar_tac
    split
    · have hj' : j.val < b.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      apply WP.spec_bind (comes_first_spec x y)
      intro first hfirst
      rw [pairsOf_drop hi', pairsOf_drop hj', ← hx, ← hy, List.merge, ← hfirst]
      cases first
      · simp only [Bool.false_eq_true, ite_false]
        step as ⟨out', hout'⟩
        step as ⟨next, hnext⟩
        apply WP.spec_mono (merge_loop_spec a b out' i next hi (by omega) total
          (by simp [hout', hnext]; omega))
        rintro ⟨r, i', j'⟩ ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        rw [h4, hnext, pairsOf_drop hi', ← hx]
        simp [pairsOf, hout']
      · simp only [ite_true]
        step as ⟨out', hout'⟩
        step as ⟨next, hnext⟩
        apply WP.spec_mono (merge_loop_spec a b out' next j (by omega) hj total
          (by simp [hout', hnext]; omega))
        rintro ⟨r, i', j'⟩ ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        rw [h4, hnext, pairsOf_drop hj', ← hy]
        simp [pairsOf, hout']
    · simp only [WP.spec_ok]
      refine ⟨hi, hj, room, ?_⟩
      rw [pairsOf_done (pairs := b) (by scalar_tac)]
      simp
  · simp only [WP.spec_ok]
    refine ⟨hi, hj, room, ?_⟩
    rw [pairsOf_done (pairs := a) (by scalar_tac)]
    simp
termination_by (a.val.length - i.val) + (b.val.length - j.val)
decreasing_by all_goals (have := one_val; omega)

theorem merge_spec (a b : alloc.vec.Vec views.Pair)
    (total : a.val.length + b.val.length ≤ Usize.max) :
    views.merge a b ⦃ r =>
      pairsOf r = List.merge (pairsOf a) (pairsOf b) Venation.Pair.before? ⦄ := by
  unfold views.merge
  apply WP.spec_bind (merge_loop_spec a b (alloc.vec.Vec.new views.Pair) 0#usize 0#usize
    (by simp) (by simp) total (by simp))
  rintro ⟨out, i, j⟩ ⟨hi, hj, length, same⟩
  simp only at hi hj length same ⊢
  apply WP.spec_bind (append_loop_spec a out i (by omega))
  intro more hmore
  have : more.val.length = out.val.length + (a.val.length - i.val) := by
    have := congrArg List.length hmore
    simpa [pairsOf] using this
  apply WP.spec_mono (append_loop_spec b more j (by omega))
  intro r hr
  rw [hr, hmore, same, no_pairs_yet]
  simp

theorem sorted_spec (pairs : alloc.vec.Vec views.Pair) (start size : Usize)
    (h : start.val + size.val ≤ pairs.val.length) :
    views.sorted pairs start size ⦃ r => pairsOf r =
      (((pairsOf pairs).drop start.val).take size.val).mergeSort Venation.Pair.before? ⦄ := by
  unfold views.sorted
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rename_i none_
    simp [none_, no_pairs_yet]
  · rename_i some_
    have : size.val ≠ 0 := fun h => some_ (UScalar.eq_of_val_eq h)
    split
    · rename_i one
      have hs : start.val < pairs.val.length := by simp only [one, one_val] at h; omega
      step as ⟨pair, hpair⟩
      step as ⟨out, hout⟩
      rw [pairsOf_drop hs, one, one_val, List.take_succ_cons, List.take_zero,
        List.mergeSort_singleton, ← hpair]
      simp [pairsOf, hout]
    · rename_i many
      have : size.val ≠ 1 := fun h => many (UScalar.eq_of_val_eq h)
      have := pairs.property
      step as ⟨right, hright⟩
      have half : right.val = size.val / 2 := by simpa using hright
      step as ⟨left, hleft⟩
      have halves : left.val + right.val = size.val := by omega
      apply WP.spec_bind (sorted_spec pairs start left (by omega))
      intro a ha
      step as ⟨middle, hmiddle⟩
      apply WP.spec_bind (sorted_spec pairs middle right (by omega))
      intro b hb
      have lengthA : a.val.length = left.val := by
        have := congrArg List.length ha
        simp only [List.length_mergeSort, List.length_take, List.length_drop,
          pairsOf_length] at this
        omega
      have lengthB : b.val.length = right.val := by
        have := congrArg List.length hb
        simp only [List.length_mergeSort, List.length_take, List.length_drop,
          pairsOf_length] at this
        omega
      apply WP.spec_mono (merge_spec a b (by scalar_tac))
      intro r hr
      rw [hr, ha, hb, ← List.mergeSort_append, ← halves, List.take_add, List.drop_drop, hmiddle]
      · simp only [List.length_take, List.length_drop, pairsOf_length]
        omega
      · simp only [List.length_take, List.length_drop, pairsOf_length]
        omega
termination_by size.val
decreasing_by all_goals omega

theorem has_either_loop_spec (chosen : alloc.vec.Vec views.Pair) (pair : views.Pair) (i : Usize) :
    views.has_either_loop chosen pair i ⦃ b => b = ((pairsOf chosen).drop i.val).any
      fun t => t.old == (pairOf pair).old || t.new == (pairOf pair).new ⦄ := by
  unfold views.has_either_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < chosen.val.length := by scalar_tac
    rw [pairsOf_drop hi, List.any_cons]
    step as ⟨one, hone⟩
    rw [← hone]
    split
    · rename_i same
      simp [pairOf, same]
    · rename_i old
      have old : one.old.val ≠ pair.old.val := fun h => old (UScalar.eq_of_val_eq h)
      split
      · rename_i same
        simp [pairOf, same]
      · rename_i new
        have new : one.new.val ≠ pair.new.val := fun h => new (UScalar.eq_of_val_eq h)
        step as ⟨next, hnext⟩
        apply WP.spec_mono (has_either_loop_spec chosen pair next)
        intro r hr
        rw [hr, hnext]
        simp [pairOf, old, new]
  · rw [pairsOf_done (by scalar_tac)]
    simp
termination_by chosen.val.length - i.val
decreasing_by scalar_decr_tac

theorem take_free_loop_spec (pairs chosen : alloc.vec.Vec views.Pair) (i : Usize)
    (room : chosen.val.length ≤ i.val) :
    views.take_free_loop pairs chosen i ⦃ r =>
      pairsOf r = Venation.takeFree (pairsOf chosen) ((pairsOf pairs).drop i.val) ⦄ := by
  unfold views.take_free_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < pairs.val.length := by scalar_tac
    rw [pairsOf_drop hi, Venation.takeFree]
    step as ⟨pair, hpair⟩
    rw [← hpair]
    have either := has_either_loop_spec chosen pair 0#usize
    rw [zero_val, List.drop_zero] at either
    apply WP.spec_bind either
    intro b hb
    rw [← hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨chosen', hchosen'⟩
      step as ⟨next, hnext⟩
      apply WP.spec_mono (take_free_loop_spec pairs chosen' next (by simp [hchosen']; omega))
      intro r hr
      rw [hr, hnext]
      simp [pairsOf, hchosen']
    · simp only [ite_true]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (take_free_loop_spec pairs chosen next (by omega))
      intro r hr
      rw [hr, hnext]
  · rw [pairsOf_done (by scalar_tac), Venation.takeFree]
    simp
termination_by pairs.val.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- For any pairs at all, the Rust suggests what the model does, in the same order. -/
theorem suggest_renames_spec (pairs : alloc.vec.Vec views.Pair) :
    views.suggest_renames pairs ⦃ r =>
      pairsOf r = Venation.suggestRenames (pairsOf pairs) ⦄ := by
  unfold views.suggest_renames Venation.suggestRenames
  have few := likely_loop_spec pairs (alloc.vec.Vec.new views.Pair) 0#usize (by simp)
  rw [zero_val, List.drop_zero, no_pairs_yet, List.nil_append] at few
  apply WP.spec_bind few
  intro likely hlikely
  apply WP.spec_bind (sorted_spec likely 0#usize (alloc.vec.Vec.len likely) (by simp))
  intro inOrder hinOrder
  have all : (pairsOf likely).take (alloc.vec.Vec.len likely).val = pairsOf likely :=
    List.take_of_length_le (by simp [pairsOf])
  rw [zero_val, List.drop_zero, all, hlikely] at hinOrder
  have answer := take_free_loop_spec inOrder (alloc.vec.Vec.new views.Pair) 0#usize (by simp)
  rwa [zero_val, List.drop_zero, no_pairs_yet, hinOrder] at answer

/-! ## What follows, about the Rust itself

These are statements 4 and 5 of the spec. `open_view` never changes a place: it only reads the
view, and doesn't return any places.
-/

theorem open_view_some {count : Usize} {view : views.View} {exist matching : alloc.vec.Vec Usize} :
    views.open_view count view exist matching ⦃ r => ∀ opened, r = some opened →
      positionsOf opened.new = (Venation.openView (viewOf view) (positionsOf exist)
        (positionsOf matching)).new ∧
      positionsOf opened.gone = (Venation.openView (viewOf view) (positionsOf exist)
        (positionsOf matching)).gone ⦄ := by
  apply WP.spec_mono (open_view_spec count view exist matching)
  intro r hr opened some_
  split at hr
  · obtain ⟨other, eq, same⟩ := hr
    obtain rfl : opened = other := Option.some.inj (some_.symm.trans eq)
    rw [← same]
    exact ⟨rfl, rfl⟩
  · rw [hr] at some_
    cases some_

/-- New means that it matches the filters now and didn't when the view was saved. -/
theorem new_mark (count : Usize) (view : views.View) (exist matching : alloc.vec.Vec Usize) :
    views.open_view count view exist matching ⦃ r => ∀ opened, r = some opened →
      ∀ id, id ∈ positionsOf opened.new ↔
        id ∈ positionsOf matching ∧ id ∉ positionsOf view.known ⦄ := by
  apply WP.spec_mono open_view_some
  intro r hr opened some_ id
  rw [(hr opened some_).1]
  exact Venation.new_mark _ _ _ id

/-- Gone means that it was there when the view was saved and isn't now. -/
theorem gone_mark (count : Usize) (view : views.View) (exist matching : alloc.vec.Vec Usize) :
    views.open_view count view exist matching ⦃ r => ∀ opened, r = some opened →
      ∀ id, id ∈ positionsOf opened.gone ↔
        id ∈ positionsOf view.known ∧ id ∉ positionsOf exist ⦄ := by
  apply WP.spec_mono open_view_some
  intro r hr opened some_ id
  rw [(hr opened some_).2]
  exact Venation.gone_mark _ _ _ id

theorem save_view_some {count : Usize} {view : views.View} {matching shown : alloc.vec.Vec Usize} :
    views.save_view count view matching shown ⦃ r => ∀ after, r = some after →
      viewOf after =
        Venation.saveView (viewOf view) (positionsOf matching) (positionsOf shown) ⦄ := by
  apply WP.spec_mono (save_view_spec count view matching shown)
  intro r hr after some_
  subst some_
  split at hr
  · exact Option.some.inj hr
  · cases hr

/-- Saving keeps the place of every box that's still shown. -/
theorem save_keeps_places (count : Usize) (view : views.View)
    (matching shown : alloc.vec.Vec Usize) :
    views.save_view count view matching shown ⦃ r => ∀ after, r = some after →
      ∀ id ∈ positionsOf shown,
        Venation.placeOf (placesOf after.places) id =
          Venation.placeOf (placesOf view.places) id ⦄ := by
  apply WP.spec_mono save_view_some
  intro r hr after some_ id h
  have := Venation.save_keeps_places (viewOf view) (positionsOf matching) h
  rwa [← hr after some_] at this

/-- Saving a view and opening it again on the same code gives no marks. -/
theorem save_clears_marks (count : Usize) (view : views.View)
    (exist matching shown : alloc.vec.Vec Usize)
    (h : ∀ id ∈ positionsOf matching, id ∈ positionsOf exist) :
    views.save_view count view matching shown ⦃ r => ∀ after, r = some after →
      views.open_view count after exist matching ⦃ r => ∀ opened, r = some opened →
        positionsOf opened.new = [] ∧ positionsOf opened.gone = [] ⦄ ⦄ := by
  apply WP.spec_mono save_view_some
  intro r hr after some_
  apply WP.spec_mono open_view_some
  intro r' hr' opened some_'
  obtain ⟨new, gone⟩ := hr' opened some_'
  rw [new, gone, hr after some_]
  exact Venation.save_clears_marks (viewOf view) (positionsOf shown) h

theorem accept_rename_some {count : Usize} {exist : alloc.vec.Vec Usize}
    {moves : alloc.vec.Vec views.Move} {view : views.View} :
    views.accept_rename count exist moves view ⦃ r => ∀ after, r = some after →
      Venation.acceptRename (positionsOf exist) (movesOf moves) (viewOf view) =
        some (viewOf after) ⦄ := by
  apply WP.spec_mono (accept_rename_spec count exist moves view)
  intro r hr after some_
  subst some_
  split at hr
  · exact hr.symm
  · cases hr

/-- Accepting a rename gives each new item the old one's place, even if it had its own. -/
theorem rename_old_place_wins (count : Usize) (exist : alloc.vec.Vec Usize)
    (moves : alloc.vec.Vec views.Move) (view : views.View) :
    views.accept_rename count exist moves view ⦃ r => ∀ after, r = some after →
      ∀ move ∈ movesOf moves, (Venation.placeOf (placesOf view.places) move.old).isSome →
        Venation.placeOf (placesOf after.places) move.new =
          Venation.placeOf (placesOf view.places) move.old ⦄ := by
  apply WP.spec_mono accept_rename_some
  intro r hr after some_ move hm has
  exact Venation.rename_old_place_wins (hr after some_) hm has

/-- If the old one had no place, the new one stays where it is. -/
theorem rename_without_old_place (count : Usize) (exist : alloc.vec.Vec Usize)
    (moves : alloc.vec.Vec views.Move) (view : views.View) :
    views.accept_rename count exist moves view ⦃ r => ∀ after, r = some after →
      ∀ move ∈ movesOf moves, Venation.placeOf (placesOf view.places) move.old = none →
        Venation.placeOf (placesOf after.places) move.new =
          Venation.placeOf (placesOf view.places) move.new ⦄ := by
  apply WP.spec_mono accept_rename_some
  intro r hr after some_ move hm hasNot
  exact Venation.rename_without_old_place (hr after some_) hm hasNot

/-- It moves nothing else. -/
theorem rename_moves_nothing_else (count : Usize) (exist : alloc.vec.Vec Usize)
    (moves : alloc.vec.Vec views.Move) (view : views.View) :
    views.accept_rename count exist moves view ⦃ r => ∀ after, r = some after →
      ∀ id, id ∉ (movesOf moves).map (·.old) → id ∉ (movesOf moves).map (·.new) →
        Venation.placeOf (placesOf after.places) id =
          Venation.placeOf (placesOf view.places) id ⦄ := by
  apply WP.spec_mono accept_rename_some
  intro r hr after some_ id notOld notNew
  exact Venation.rename_moves_nothing_else (hr after some_) notOld notNew

/-- The old one is gone from the view, and so is its mark. -/
theorem rename_forgets_the_old (count : Usize) (exist : alloc.vec.Vec Usize)
    (moves : alloc.vec.Vec views.Move) (view : views.View) :
    views.accept_rename count exist moves view ⦃ r => ∀ after, r = some after →
      ∀ move ∈ movesOf moves, Venation.placeOf (placesOf after.places) move.old = none ∧
        move.old ∉ positionsOf after.known ⦄ := by
  apply WP.spec_mono accept_rename_some
  intro r hr after some_ move hm
  exact Venation.rename_forgets_the_old (hr after some_) hm

/-- It only suggests a rename if more than half the members match, and never offers one class
twice. -/
theorem suggestions_are_likely (pairs : alloc.vec.Vec views.Pair) :
    views.suggest_renames pairs ⦃ r =>
      (∀ pair ∈ pairsOf r, pair ∈ pairsOf pairs ∧ pair.of < 2 * pair.shared) ∧
        (pairsOf r).Pairwise fun a b => a.old ≠ b.old ∧ a.new ≠ b.new ⦄ := by
  apply WP.spec_mono (suggest_renames_spec pairs)
  intro r hr
  rw [hr]
  exact Venation.suggestions_are_likely (pairsOf pairs)

end VenationVerify
