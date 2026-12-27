import Venation
import VenationVerify.Rust

/-!
# The Rust in `core/` does what the model says

`Rust.lean` is made by Aeneas from `core/src/lib.rs`. A statement `f x ⦃ r => P ⦄` says that
`f x` finishes, doesn't crash, and gives an `r` for which `P` holds.
-/

open Aeneas Aeneas.Std Result

namespace VenationVerify

open VenationCore (ids_in_order ids_in_order_loop has_id has_id_loop link_ok first_broken_link
  first_broken_link_loop keep_places keep_places_loop)

/-! ## Reading the Rust values as the model's -/

def idsOf (ids : alloc.vec.Vec U32) : List Nat := ids.val.map (·.val)

def linkOf (link : VenationCore.Link) : Venation.Link := ⟨link.source.val, link.target.val⟩

def linksOf (links : alloc.vec.Vec VenationCore.Link) : List Venation.Link :=
  links.val.map linkOf

def placeOf (place : VenationCore.Place) : Venation.Place := ⟨place.item.val, place.row.val⟩

def placesOf (places : alloc.vec.Vec VenationCore.Place) : List Venation.Place :=
  places.val.map placeOf

def verdictOf : VenationCore.Verdict → Venation.Verdict
  | .Valid => .valid
  | .IdsNotInOrder => .idsNotInOrder
  | .BrokenLink i => .brokenLink i.val

/-! ## Ids in order -/

theorem inOrder_iff_neighbours (l : List Nat) :
    Venation.InOrder l ↔ ∀ j, (h : j + 1 < l.length) → l[j] < l[j + 1] := by
  unfold Venation.InOrder
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]

theorem ids_in_order_loop_spec (ids : alloc.vec.Vec U32) (i : Usize) (positive : 0 < i.val) :
    ids_in_order_loop ids i ⦃ b => b = true ↔
      ∀ j, i.val ≤ j + 1 → (h : j + 1 < ids.val.length) →
        (ids.val[j]).val < (ids.val[j + 1]).val ⦄ := by
  unfold ids_in_order_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · step as ⟨before, hbefore⟩
    -- Said the other way round, because `simp` would loop on both.
    have hi : i.val = before.val + 1 := by scalar_tac
    clear hbefore
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall]
      refine ⟨before.val, by omega, by scalar_tac, ?_⟩
      simp only [hi] at hb
      rw [← ha, ← hb]
      scalar_tac
    · step as ⟨next, hnext⟩
      have rest := ids_in_order_loop_spec ids next (by scalar_tac)
      apply WP.spec_mono rest
      intro r hr
      rw [hr]
      constructor
      · intro all j hj h
        by_cases same : j = before.val
        · subst same
          simp only [hi] at hb
          rw [← ha, ← hb]
          scalar_tac
        · exact all j (by scalar_tac) h
      · intro all j hj h
        exact all j (by scalar_tac) h
  · simp only [WP.spec_ok, true_iff]
    intro j hj h
    scalar_tac
termination_by ids.val.length - i.val
decreasing_by clear hb ha hi; scalar_decr_tac

@[step]
theorem ids_in_order_spec (ids : alloc.vec.Vec U32) :
    ids_in_order ids ⦃ b => b = true ↔ Venation.InOrder (idsOf ids) ⦄ := by
  unfold ids_in_order
  apply WP.spec_mono (ids_in_order_loop_spec ids 1#usize (by simp))
  intro b hb
  rw [hb, inOrder_iff_neighbours]
  simp [idsOf]

/-! ## Binary search -/

theorem has_id_loop_spec (ids : alloc.vec.Vec U32) (id : U32) (low high : Usize)
    (order : Venation.InOrder (idsOf ids))
    (le : low.val ≤ high.val) (bound : high.val ≤ ids.val.length)
    (below : ∀ j, j < low.val → (h : j < ids.val.length) → (ids.val[j]).val < id.val)
    (above : ∀ j, high.val ≤ j → (h : j < ids.val.length) → id.val < (ids.val[j]).val) :
    has_id_loop ids id low high ⦃ b => b = true ↔ id.val ∈ idsOf ids ⦄ := by
  have rising : ∀ i j, (hi : i < ids.val.length) → (hj : j < ids.val.length) → i < j →
      (ids.val[i]).val < (ids.val[j]).val := by
    intro i j hi hj lt
    have := List.pairwise_iff_getElem.mp order i j (by simpa [idsOf]) (by simpa [idsOf]) lt
    simpa [idsOf] using this
  unfold has_id_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · step as ⟨width, hwidth⟩
    step as ⟨half, hhalf⟩
    step as ⟨middle, hmiddle⟩
    have hlt : middle.val < ids.val.length := by scalar_tac
    step as ⟨found, hfound⟩
    split
    · rename_i same
      simp only [WP.spec_ok, true_iff]
      rw [← same, hfound]
      exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
    · rename_i differs
      have ne : found.val ≠ id.val := fun h => differs (UScalar.eq_of_val_eq h)
      split
      · rename_i less
        step as ⟨next, hnext⟩
        apply has_id_loop_spec ids id next high order (by scalar_tac) bound _ above
        intro j hj h
        have hf : (ids.val[middle.val]).val < id.val := by rw [← hfound]; scalar_tac
        rcases Nat.lt_or_ge j middle.val with lt | ge
        · exact Nat.lt_trans (rising j middle.val h hlt lt) hf
        · have : j = middle.val := by scalar_tac
          subst this
          exact hf
      · rename_i notLess
        apply has_id_loop_spec ids id low middle order (by scalar_tac) (by scalar_tac) below
        intro j hj h
        have hf : id.val < (ids.val[middle.val]).val := by rw [← hfound]; scalar_tac
        rcases Nat.lt_or_ge middle.val j with lt | ge
        · exact Nat.lt_trans hf (rising middle.val j hlt h lt)
        · have : j = middle.val := by omega
          subst this
          exact hf
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro mem
    simp only [idsOf, List.mem_map] at mem
    obtain ⟨x, hx, eq⟩ := mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rcases Nat.lt_or_ge j low.val with lt | ge
    · have := below j lt hj
      omega
    · have := above j (by scalar_tac) hj
      omega
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem has_id_spec (ids : alloc.vec.Vec U32) (id : U32)
    (order : Venation.InOrder (idsOf ids)) :
    has_id ids id ⦃ b => b = true ↔ id.val ∈ idsOf ids ⦄ := by
  unfold has_id
  apply has_id_loop_spec ids id _ _ order
  · simp
  · simp
  · intro j hj; simp at hj
  · intro j hj h; simp at hj; omega

/-! ## Links -/

@[step]
theorem link_ok_spec (ids : alloc.vec.Vec U32) (link : VenationCore.Link)
    (order : Venation.InOrder (idsOf ids)) :
    link_ok ids link ⦃ b => b = true ↔ Venation.LinkOk (idsOf ids) (linkOf link) ⦄ := by
  unfold link_ok
  step as ⟨source, hsource⟩
  split
  · step as ⟨target, htarget⟩
    simp_all [Venation.LinkOk, linkOf]
  · simp_all [Venation.LinkOk, linkOf]

/-- What `first_broken_link` answers, from position `i` on. -/
theorem first_broken_link_loop_spec (ids : alloc.vec.Vec U32)
    (links : alloc.vec.Vec VenationCore.Link) (i : Usize)
    (order : Venation.InOrder (idsOf ids))
    (fine : ∀ j, j < i.val → (h : j < links.val.length) →
      Venation.LinkOk (idsOf ids) (linkOf links.val[j])) :
    first_broken_link_loop ids links i ⦃ r => r.map (·.val) =
      (linksOf links).findIdx? (fun link => ¬ Venation.LinkOk (idsOf ids) link) ⦄ := by
  unfold first_broken_link_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < links.val.length := by scalar_tac
    step as ⟨link, hlink⟩
    step as ⟨good, hgood⟩
    split
    · rename_i isGood
      step as ⟨next, hnext⟩
      apply first_broken_link_loop_spec ids links next order
      intro j hj h
      by_cases same : j = i.val
      · subst same
        rw [← hlink]
        exact hgood.mp isGood
      · exact fine j (by scalar_tac) h
    · rename_i isBad
      simp only [WP.spec_ok, Option.map_some]
      symm
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simpa [linksOf] using hi, ?_, ?_⟩
      · simp only [linksOf, List.getElem_map, ← hlink]
        simpa using fun h => isBad (hgood.mpr h)
      · intro j hj
        simpa [linksOf] using fine j hj (by omega)
  · simp only [WP.spec_ok, Option.map_none]
    symm
    rw [List.findIdx?_eq_none_iff]
    intro link mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    have hj' : j < links.val.length := by simpa [linksOf] using hj
    simpa [linksOf] using fine j (by scalar_tac) hj'
termination_by links.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem first_broken_link_spec (ids : alloc.vec.Vec U32)
    (links : alloc.vec.Vec VenationCore.Link) (order : Venation.InOrder (idsOf ids)) :
    first_broken_link ids links ⦃ r => r.map (·.val) =
      (linksOf links).findIdx? (fun link => ¬ Venation.LinkOk (idsOf ids) link) ⦄ := by
  unfold first_broken_link
  apply first_broken_link_loop_spec ids links _ order
  intro j hj
  simp at hj

/-! ## The whole check -/

/-- For any input at all, the Rust check finishes with the model's answer. -/
theorem check_spec (ids : alloc.vec.Vec U32) (links : alloc.vec.Vec VenationCore.Link) :
    VenationCore.check ids links ⦃ v =>
      verdictOf v = Venation.check (idsOf ids) (linksOf links) ⦄ := by
  unfold VenationCore.check
  step as ⟨ordered, hordered⟩
  split
  · rename_i yes
    have order := hordered.mp yes
    step as ⟨broken, hbroken⟩
    cases broken with
    | none =>
      simp only [WP.spec_ok, verdictOf, Venation.check, order, ite_true]
      rw [← hbroken]; rfl
    | some i =>
      simp only [WP.spec_ok, verdictOf, Venation.check, order, ite_true]
      rw [← hbroken]; rfl
  · rename_i no
    have disorder : ¬ Venation.InOrder (idsOf ids) := fun h => no (hordered.mpr h)
    simp [verdictOf, Venation.check, disorder]

/-- The Rust says a graph is valid exactly when nothing dangles and no id is repeated. -/
theorem check_accepts_exactly_valid (ids : alloc.vec.Vec U32)
    (links : alloc.vec.Vec VenationCore.Link) :
    VenationCore.check ids links ⦃ v =>
      v = .Valid ↔ Venation.Valid (idsOf ids) (linksOf links) ⦄ := by
  apply WP.spec_mono (check_spec ids links)
  intro v hv
  rw [← Venation.check_valid_iff, ← hv]
  cases v <;> simp [verdictOf]

/-! ## Saved places -/

theorem keep_places_loop_spec (ids : alloc.vec.Vec U32)
    (places kept : alloc.vec.Vec VenationCore.Place) (i : Usize)
    (order : Venation.InOrder (idsOf ids))
    (room : kept.val.length ≤ i.val)
    (sofar : placesOf kept =
      Venation.keepPlaces (idsOf ids) ((placesOf places).take i.val)) :
    keep_places_loop ids places kept i ⦃ r =>
      placesOf r = Venation.keepPlaces (idsOf ids) (placesOf places) ⦄ := by
  unfold keep_places_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < places.val.length := by scalar_tac
    step as ⟨place, hplace⟩
    step as ⟨there, hthere⟩
    have grow : (placesOf places).take (i.val + 1) =
        (placesOf places).take i.val ++ [placeOf place] := by
      rw [List.take_add_one]
      simp [placesOf, hplace, hi]
    split
    · rename_i yes
      have mem := hthere.mp yes
      step as ⟨kept', hkept'⟩
      step as ⟨next, hnext⟩
      apply keep_places_loop_spec ids places kept' next order
      · rw [hkept']; simp; scalar_tac
      · rw [hnext, grow]
        simp only [Venation.keepPlaces, List.filter_append] at sofar ⊢
        rw [← sofar]
        simp [placesOf, hkept', placeOf, mem]
    · rename_i no
      have absent : place.item.val ∉ idsOf ids := fun h => no (hthere.mpr h)
      step as ⟨next, hnext⟩
      apply keep_places_loop_spec ids places kept next order (by scalar_tac)
      rw [hnext, grow]
      simp only [Venation.keepPlaces, List.filter_append] at sofar ⊢
      rw [← sofar]
      simp [placeOf, absent]
  · simp only [WP.spec_ok]
    rw [sofar, List.take_of_length_le]
    simp only [placesOf, List.length_map]
    scalar_tac
termination_by places.val.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- For any input at all: nothing if the ids are out of order, else the model's places. -/
theorem keep_places_spec (ids : alloc.vec.Vec U32)
    (places : alloc.vec.Vec VenationCore.Place) :
    keep_places ids places ⦃ r => r.map placesOf =
      if Venation.InOrder (idsOf ids) then
        some (Venation.keepPlaces (idsOf ids) (placesOf places))
      else none ⦄ := by
  unfold keep_places
  step as ⟨ordered, hordered⟩
  split
  · rename_i yes
    have order := hordered.mp yes
    apply WP.spec_bind (keep_places_loop_spec ids places _ _ order (by simp)
      (by simp [placesOf, Venation.keepPlaces]))
    intro kept hkept
    simp [order, hkept]
  · rename_i no
    have disorder : ¬ Venation.InOrder (idsOf ids) := fun h => no (hordered.mpr h)
    simp [disorder]

end VenationVerify
