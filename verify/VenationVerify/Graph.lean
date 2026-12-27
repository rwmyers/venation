import Venation.Theorems
import VenationVerify.Rust

/-!
# `core/src/graph.rs` does what `lean/Venation/Graph.lean` says

`Rust.lean` is made by Aeneas from `core/src/`. A statement `f x ⦃ r => P ⦄` says that `f x`
finishes, doesn't crash, and gives an `r` for which `P` holds.
-/

open Aeneas Aeneas.Std Result
open VenationCore

namespace VenationVerify

/-! ## Reading the Rust values as the model's -/

def numbersOf (ids : alloc.vec.Vec U32) : List Nat := ids.val.map (·.val)

def kindOf : graph.Kind → Venation.Kind
  | .Class => .class
  | .Field => .field
  | .Method => .method
  | .Function => .function

def certaintyOf : graph.Certainty → Venation.Certainty
  | .Certain => .certain
  | .Guessed => .guessed
  | .Unknown => .unknown

def linkKindOf : graph.LinkKind → Venation.LinkKind
  | .Inherits => .inherits
  | .Implements => .implements
  | .Uses => .uses

def itemOf (item : graph.Item) : Venation.Item where
  id := item.id.val
  kind := kindOf item.kind
  owner := item.owner.map (·.val)
  types := numbersOf item.types
  files := numbersOf item.files

def linkOf (link : graph.Link) : Venation.Link where
  kind := linkKindOf link.kind
  source := link.source.val
  target := link.target.map (·.val)
  via := link.via.map (·.val)
  certainty := certaintyOf link.certainty
  reason := link.reason

def callOf (call : graph.Call) : Venation.Call where
  targets := numbersOf call.targets
  certainty := certaintyOf call.certainty
  reason := call.reason

def bodyOf (body : graph.Body) : Venation.Body where
  owner := body.owner.val
  calls := body.calls.val.map callOf

def graphOf (g : graph.Graph) : Venation.Graph where
  files := numbersOf g.files
  items := g.items.val.map itemOf
  links := g.links.val.map linkOf
  bodies := g.bodies.val.map bodyOf

def ruleOf : graph.Rule → Venation.Rule
  | .RepeatedId => .repeatedId
  | .OwnerNotAClass => .ownerNotAClass
  | .OwnerIsItself => .ownerIsItself
  | .TypeNotAClass => .typeNotAClass
  | .FileNotListed => .fileNotListed
  | .SourceWrong => .sourceWrong
  | .TargetNotAClass => .targetNotAClass
  | .ViaNotAField => .viaNotAField
  | .ViaOfAnotherClass => .viaOfAnotherClass
  | .BodyWithoutFunction => .bodyWithoutFunction
  | .CallTargetWrong => .callTargetWrong
  | .CertainNotOne => .certainNotOne
  | .GuessedWithoutTarget => .guessedWithoutTarget
  | .GuessedWithoutReason => .guessedWithoutReason
  | .UnknownWithTarget => .unknownWithTarget

def spotOf : graph.Spot → Venation.Spot
  | .Item i => .item i.val
  | .Link i => .link i.val
  | .Body i => .body i.val
  | .Call body i => .call body.val i.val

def problemOf (problem : graph.Problem) : Venation.Problem :=
  ⟨ruleOf problem.rule, spotOf problem.spot⟩

theorem same_number (a b : U32) : (a.val == b.val) = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.val ≠ b.val := fun eq => h (UScalar.eq_of_val_eq eq)
    simp [h, this]

theorem zero_val : (0#usize).val = 0 := by simp

theorem one_val : (1#usize).val = 1 := by simp

/-! ## Ids in order -/

theorem first_out_of_order_loop_spec (items : alloc.vec.Vec graph.Item) (i : Usize)
    (positive : 0 < i.val) :
    graph.first_out_of_order_loop items i ⦃ r =>
      r.map (fun i => (⟨.repeatedId, .item i.val⟩ : Venation.Problem)) =
        Venation.orderProblem.go i.val
          ((items.val.map (·.id.val)).drop (i.val - 1)) ⦄ := by
  unfold graph.first_out_of_order_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · step as ⟨before, hbefore⟩
    -- Said the other way round, because `simp` would loop on both.
    have hi : i.val = before.val + 1 := by scalar_tac
    clear hbefore
    have hlt : before.val + 1 < items.val.length := by scalar_tac
    have two : (items.val.map (·.id.val)).drop (i.val - 1) =
        (items.val[before.val]).id.val :: (items.val[before.val + 1]).id.val ::
          (items.val.map (·.id.val)).drop (before.val + 2) := by
      rw [hi, Nat.add_sub_cancel, List.drop_eq_getElem_cons (by simp; omega),
        List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [two]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp only [hi] at hb
    simp only [Venation.orderProblem.go, ← ha, ← hb]
    split
    · rename_i ge
      have : ¬ a.id.val < b.id.val := by scalar_tac
      simp [this]
    · rename_i lt
      have : a.id.val < b.id.val := by scalar_tac
      step as ⟨next, hnext⟩
      apply WP.spec_mono (first_out_of_order_loop_spec items next (by scalar_tac))
      intro r hr
      have at_next : next.val - 1 = before.val + 1 := by omega
      rw [hr, at_next, List.drop_eq_getElem_cons (by simp; omega)]
      simp [← hb, this, hnext]
  · have short : ((items.val.map (·.id.val)).drop (i.val - 1)).length ≤ 1 := by
      simp only [List.length_drop, List.length_map]; scalar_tac
    simp only [WP.spec_ok, Option.map_none]
    generalize (items.val.map (·.id.val)).drop (i.val - 1) = l at short
    match l, short with
    | [], _ => rfl
    | [_], _ => rfl
termination_by items.val.length - i.val
decreasing_by omega

theorem first_out_of_order_spec (items : alloc.vec.Vec graph.Item) :
    graph.first_out_of_order items ⦃ r =>
      r.map (fun i => (⟨.repeatedId, .item i.val⟩ : Venation.Problem)) =
        Venation.orderProblem (items.val.map (·.id.val)) ⦄ := by
  unfold graph.first_out_of_order
  apply WP.spec_mono (first_out_of_order_loop_spec items 1#usize (by simp))
  intro r hr
  simpa [Venation.orderProblem] using hr

/-! ## Looking an item up -/

/-- The items are in the order of their ids. -/
def Ordered (items : alloc.vec.Vec graph.Item) : Prop :=
  Venation.InOrder (items.val.map (·.id.val))

theorem Ordered.rising {items : alloc.vec.Vec graph.Item} (order : Ordered items) {i j : Nat}
    (hi : i < items.val.length) (hj : j < items.val.length) (lt : i < j) :
    (items.val[i]).id.val < (items.val[j]).id.val := by
  have := List.pairwise_iff_getElem.mp order i j (by simpa) (by simpa) lt
  simpa using this

theorem find_item_loop_spec (items : alloc.vec.Vec graph.Item) (id : U32) (low high : Usize)
    (order : Ordered items) (le : low.val ≤ high.val) (bound : high.val ≤ items.val.length)
    (below : ∀ j, j < low.val → (h : j < items.val.length) → (items.val[j]).id.val < id.val)
    (above : ∀ j, high.val ≤ j → (h : j < items.val.length) → id.val < (items.val[j]).id.val) :
    graph.find_item_loop items id low high ⦃ r =>
      match r with
      | none => ∀ item ∈ items.val, item.id.val ≠ id.val
      | some i => ∃ h : i.val < items.val.length, (items.val[i.val]).id.val = id.val ⦄ := by
  unfold graph.find_item_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · step as ⟨width, hwidth⟩
    step as ⟨half, hhalf⟩
    step as ⟨middle, hmiddle⟩
    have hlt : middle.val < items.val.length := by scalar_tac
    step as ⟨found, hfound⟩
    split
    · rename_i same
      simp only [WP.spec_ok]
      exact ⟨hlt, by rw [← same, hfound]⟩
    · rename_i differs
      have ne : found.id.val ≠ id.val := fun h => differs (UScalar.eq_of_val_eq h)
      split
      · rename_i less
        step as ⟨next, hnext⟩
        apply find_item_loop_spec items id next high order (by scalar_tac) bound _ above
        intro j hj h
        have hf : (items.val[middle.val]).id.val < id.val := by rw [← hfound]; scalar_tac
        rcases Nat.lt_or_ge j middle.val with lt | ge
        · exact Nat.lt_trans (order.rising h hlt lt) hf
        · have : j = middle.val := by scalar_tac
          subst this
          exact hf
      · rename_i notLess
        apply find_item_loop_spec items id low middle order (by scalar_tac) (by scalar_tac) below
        intro j hj h
        have hf : id.val < (items.val[middle.val]).id.val := by rw [← hfound]; scalar_tac
        rcases Nat.lt_or_ge middle.val j with lt | ge
        · exact Nat.lt_trans hf (order.rising hlt h lt)
        · have : j = middle.val := by omega
          subst this
          exact hf
  · simp only [WP.spec_ok]
    intro item mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    rcases Nat.lt_or_ge j low.val with lt | ge
    · have := below j lt hj
      omega
    · have := above j (by scalar_tac) hj
      omega
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

/-- `find_item` gives a position in the list, and the item there answers any question about the
item with that id. -/
theorem find_item_spec (items : alloc.vec.Vec graph.Item) (id : U32) (order : Ordered items) :
    graph.find_item items id ⦃ r =>
      match r with
      | none => ∀ p : Venation.Item → Bool,
          (items.val.map itemOf).any (fun item => item.id == id.val && p item) = false
      | some i => ∃ h : i.val < items.val.length, ∀ p : Venation.Item → Bool,
          (items.val.map itemOf).any (fun item => item.id == id.val && p item) =
            p (itemOf items.val[i.val]) ⦄ := by
  unfold graph.find_item
  apply WP.spec_mono (find_item_loop_spec items id _ _ order (by simp) (by simp)
    (by intro j hj; simp at hj) (by intro j hj h; simp at hj; omega))
  intro r hr
  cases r with
  | none =>
    intro p
    simp only [List.any_eq_false, List.mem_map]
    rintro _ ⟨item, mem, rfl⟩
    simp [itemOf, hr item mem]
  | some i =>
    obtain ⟨h, same⟩ := hr
    refine ⟨h, fun p => ?_⟩
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨_, ⟨item, mem, rfl⟩, both⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      rw [Bool.and_eq_true, beq_iff_eq] at both
      have eq : (items.val[j]).id.val = id.val := both.1
      have : j = i.val := by
        rcases Nat.lt_trichotomy j i.val with lt | eq | gt
        · have := order.rising hj h lt; omega
        · exact eq
        · have := order.rising h hj gt; omega
      subst this
      exact both.2
    · intro yes
      exact ⟨_, ⟨_, List.getElem_mem h, rfl⟩, by simpa [itemOf, same] using yes⟩

/-! Each of these takes the model's graph `m` too, and only needs it to have the same items. -/

/-- Unfolds one of the `is_…` functions below and follows it through each kind of item. -/
macro "look_up" f:ident : tactic => `(tactic| (
  unfold $f
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (find_item_spec _ _ (by assumption))
  intro found hfound
  cases found with
  | none => simp only [WP.spec_ok]; exact (hfound _).symm
  | some i =>
    obtain ⟨h, answer⟩ := hfound
    rw [answer]
    simp only
    step as ⟨item, hitem⟩
    rw [← hitem]
    simp only [itemOf]
    cases item.kind <;> simp [kindOf, Venation.callable]))

theorem is_class_spec (items : alloc.vec.Vec graph.Item) (id : U32) (m : Venation.Graph)
    (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.is_class items id ⦃ b => b = m.has [.class] id.val ⦄ := by
  rw [Venation.Graph.has, same]
  look_up graph.is_class

theorem is_field_spec (items : alloc.vec.Vec graph.Item) (id : U32) (m : Venation.Graph)
    (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.is_field items id ⦃ b => b = m.has [.field] id.val ⦄ := by
  rw [Venation.Graph.has, same]
  look_up graph.is_field

theorem is_callable_spec (items : alloc.vec.Vec graph.Item) (id : U32) (m : Venation.Graph)
    (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.is_callable items id ⦃ b => b = m.has Venation.callable id.val ⦄ := by
  rw [Venation.Graph.has, same]
  look_up graph.is_callable

theorem is_class_or_function_spec (items : alloc.vec.Vec graph.Item) (id : U32)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.is_class_or_function items id ⦃ b => b = m.has [.class, .function] id.val ⦄ := by
  rw [Venation.Graph.has, same]
  look_up graph.is_class_or_function

theorem is_field_of_spec (items : alloc.vec.Vec graph.Item) (owner field : U32)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.is_field_of items owner field ⦃ b => b = m.hasField owner.val field.val ⦄ := by
  rw [Venation.Graph.hasField, same]
  simp only [Bool.and_assoc]
  unfold graph.is_field_of
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (find_item_spec _ _ order)
  intro found hfound
  cases found with
  | none => simp only [WP.spec_ok]; exact (hfound _).symm
  | some i =>
    obtain ⟨h, answer⟩ := hfound
    rw [answer]
    simp only
    step as ⟨item, hitem⟩
    rw [← hitem]
    simp only [itemOf]
    cases item.kind <;> cases item.owner <;> simp [kindOf, same_number]

/-! ## Lists of ids -/

theorem numbersOf_drop {ids : alloc.vec.Vec U32} {i : Nat} (h : i < ids.val.length) :
    (numbersOf ids).drop i = (ids.val[i]).val :: (numbersOf ids).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [numbersOf])]
  simp [numbersOf]

theorem numbersOf_done {ids : alloc.vec.Vec U32} {i : Nat} (h : ids.val.length ≤ i) :
    (numbersOf ids).drop i = [] := by
  simpa [numbersOf] using h

theorem all_classes_loop_spec (items : alloc.vec.Vec graph.Item) (ids : alloc.vec.Vec U32)
    (i : Usize) (m : Venation.Graph) (same : m.items = items.val.map itemOf)
    (order : Ordered items) :
    graph.all_classes_loop items ids i ⦃ b =>
      b = ((numbersOf ids).drop i.val).all (m.has [.class]) ⦄ := by
  unfold graph.all_classes_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [numbersOf_drop (by scalar_tac), List.all_cons]
    step as ⟨id, hid⟩
    rw [← hid]
    apply WP.spec_bind (is_class_spec items id m same order)
    intro good hgood
    rw [← hgood]
    split
    · rename_i yes
      step as ⟨next, hnext⟩
      apply WP.spec_mono (all_classes_loop_spec items ids next m same order)
      intro r hr
      simp [hr, yes, hnext]
    · rename_i no
      simp [no]
  · rw [numbersOf_done (by scalar_tac)]
    simp
termination_by ids.val.length - i.val
decreasing_by scalar_decr_tac

theorem all_callable_loop_spec (items : alloc.vec.Vec graph.Item) (ids : alloc.vec.Vec U32)
    (i : Usize) (m : Venation.Graph) (same : m.items = items.val.map itemOf)
    (order : Ordered items) :
    graph.all_callable_loop items ids i ⦃ b =>
      b = ((numbersOf ids).drop i.val).all (m.has Venation.callable) ⦄ := by
  unfold graph.all_callable_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [numbersOf_drop (by scalar_tac), List.all_cons]
    step as ⟨id, hid⟩
    rw [← hid]
    apply WP.spec_bind (is_callable_spec items id m same order)
    intro good hgood
    rw [← hgood]
    split
    · rename_i yes
      step as ⟨next, hnext⟩
      apply WP.spec_mono (all_callable_loop_spec items ids next m same order)
      intro r hr
      simp [hr, yes, hnext]
    · rename_i no
      simp [no]
  · rw [numbersOf_done (by scalar_tac)]
    simp
termination_by ids.val.length - i.val
decreasing_by scalar_decr_tac

theorem is_listed_loop_spec (files : alloc.vec.Vec U32) (file : U32) (i : Usize) :
    graph.is_listed_loop files file i ⦃ b =>
      b = ((numbersOf files).drop i.val).contains file.val ⦄ := by
  unfold graph.is_listed_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [numbersOf_drop (by scalar_tac), List.contains_cons]
    step as ⟨one, hone⟩
    rw [← hone]
    split
    · rename_i eq
      simp [eq]
    · rename_i differs
      have ne : file.val ≠ one.val := fun h => differs (UScalar.eq_of_val_eq h.symm)
      step as ⟨next, hnext⟩
      apply WP.spec_mono (is_listed_loop_spec files file next)
      intro r hr
      simp [hr, ne, hnext]
  · rw [numbersOf_done (by scalar_tac)]
    simp
termination_by files.val.length - i.val
decreasing_by scalar_decr_tac

theorem all_listed_loop_spec (files wanted : alloc.vec.Vec U32) (i : Usize) :
    graph.all_listed_loop files wanted i ⦃ b =>
      b = ((numbersOf wanted).drop i.val).all (numbersOf files).contains ⦄ := by
  unfold graph.all_listed_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [numbersOf_drop (by scalar_tac), List.all_cons]
    step as ⟨file, hfile⟩
    rw [← hfile]
    apply WP.spec_bind (is_listed_loop_spec files file 0#usize)
    intro good hgood
    rw [zero_val, List.drop_zero] at hgood
    rw [← hgood]
    split
    · rename_i yes
      step as ⟨next, hnext⟩
      apply WP.spec_mono (all_listed_loop_spec files wanted next)
      intro r hr
      simp [hr, yes, hnext]
    · rename_i no
      simp [no]
  · rw [numbersOf_done (by scalar_tac)]
    simp
termination_by wanted.val.length - i.val
decreasing_by scalar_decr_tac

theorem all_classes_spec (items : alloc.vec.Vec graph.Item) (ids : alloc.vec.Vec U32)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.all_classes items ids ⦃ b => b = (numbersOf ids).all (m.has [.class]) ⦄ := by
  simpa using all_classes_loop_spec items ids 0#usize m same order

theorem all_callable_spec (items : alloc.vec.Vec graph.Item) (ids : alloc.vec.Vec U32)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.all_callable items ids ⦃ b =>
      b = (numbersOf ids).all (m.has Venation.callable) ⦄ := by
  simpa using all_callable_loop_spec items ids 0#usize m same order

theorem all_listed_spec (files wanted : alloc.vec.Vec U32) :
    graph.all_listed files wanted ⦃ b =>
      b = (numbersOf wanted).all (numbersOf files).contains ⦄ := by
  simpa using all_listed_loop_spec files wanted 0#usize

/-! ## One entry -/

theorem certainty_problem_spec (certainty : graph.Certainty) (targets : Usize)
    (reason : Bool) :
    graph.certainty_problem certainty targets reason ⦃ r =>
      r.map ruleOf =
        Venation.certaintyProblem (certaintyOf certainty) targets.val reason ⦄ := by
  unfold graph.certainty_problem
  cases certainty <;> simp only [certaintyOf, Venation.certaintyProblem, Venation.need]
  · split <;> simp_all [ruleOf, UScalar.eq_equiv]
  · split
    · simp_all [ruleOf]
    · cases reason <;> simp_all [ruleOf, UScalar.eq_equiv]
  · split <;> simp_all [ruleOf, UScalar.eq_equiv]

theorem owner_problem_spec (items : alloc.vec.Vec graph.Item) (item : graph.Item)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.owner_problem items item ⦃ r =>
      r.map ruleOf =
        (Venation.need ((itemOf item).owner.all (m.has [.class])) .ownerNotAClass).or
          (Venation.need ((itemOf item).owner != some (itemOf item).id) .ownerIsItself) ⦄ := by
  unfold graph.owner_problem
  simp only [itemOf]
  cases item.owner with
  | none => simp [Venation.need]
  | some owner =>
    apply WP.spec_bind (is_class_spec items owner m same order)
    intro good hgood
    simp only [Option.map_some, Option.all_some, ← hgood]
    cases good
    · simp [Venation.need, ruleOf]
    · simp only [ite_true]
      split <;> simp_all [Venation.need, ruleOf, UScalar.eq_equiv]

theorem item_problem_spec (g : graph.Graph) (item : graph.Item) (order : Ordered g.items) :
    graph.item_problem g item ⦃ r =>
      r.map ruleOf = Venation.itemProblem (graphOf g) (itemOf item) ⦄ := by
  unfold graph.item_problem Venation.itemProblem
  rw [← Option.or_assoc]
  apply WP.spec_bind (owner_problem_spec g.items item (graphOf g) rfl order)
  intro owner howner
  rw [← howner]
  cases owner with
  | some rule => simp
  | none =>
    apply WP.spec_bind (all_classes_spec g.items item.types (graphOf g) rfl order)
    intro types htypes
    simp only [itemOf, graphOf] at htypes ⊢
    rw [← htypes]
    cases types
    · simp [Venation.need, ruleOf]
    · apply WP.spec_bind (all_listed_spec g.files item.files)
      intro files hfiles
      rw [← hfiles]
      cases files <;> simp [Venation.need, ruleOf]

theorem source_ok_spec (items : alloc.vec.Vec graph.Item) (link : graph.Link)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.source_ok items link ⦃ b =>
      b = m.has (linkOf link).kind.sources (linkOf link).source ⦄ := by
  unfold graph.source_ok
  simp only [linkOf]
  cases link.kind
  · exact is_class_spec items link.source m same order
  · exact is_class_spec items link.source m same order
  · exact is_class_or_function_spec items link.source m same order

theorem target_ok_spec (items : alloc.vec.Vec graph.Item) (link : graph.Link)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.target_ok items link ⦃ b =>
      b = (linkOf link).target.all (m.has [.class]) ⦄ := by
  unfold graph.target_ok
  simp only [linkOf]
  cases link.target with
  | none => simp
  | some target => exact is_class_spec items target m same order

theorem via_problem_spec (items : alloc.vec.Vec graph.Item) (link : graph.Link)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.via_problem items link ⦃ r =>
      r.map ruleOf =
        (Venation.need ((linkOf link).via.all (m.has [.field])) .viaNotAField).or
          (Venation.need ((linkOf link).via.all (m.hasField (linkOf link).source))
            .viaOfAnotherClass) ⦄ := by
  unfold graph.via_problem
  simp only [linkOf]
  cases link.via with
  | none => simp [Venation.need]
  | some via =>
    apply WP.spec_bind (is_field_spec items via m same order)
    intro field hfield
    simp only [Option.map_some, Option.all_some, ← hfield]
    cases field
    · simp [Venation.need, ruleOf]
    · apply WP.spec_bind (is_field_of_spec items link.source via m same order)
      intro own hown
      rw [← hown]
      cases own <;> simp [Venation.need, ruleOf]

theorem link_problem_spec (items : alloc.vec.Vec graph.Item) (link : graph.Link)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.link_problem items link ⦃ r =>
      r.map ruleOf = Venation.linkProblem m (linkOf link) ⦄ := by
  unfold graph.link_problem Venation.linkProblem
  apply WP.spec_bind (source_ok_spec items link m same order)
  intro source hsource
  rw [← hsource]
  cases source
  · simp [Venation.need, ruleOf]
  apply WP.spec_bind (target_ok_spec items link m same order)
  intro target htarget
  rw [← htarget]
  cases target
  · simp [Venation.need, ruleOf]
  rw [← Option.or_assoc (o₁ := Venation.need ((linkOf link).via.all (m.has [.field])) _)]
  apply WP.spec_bind (via_problem_spec items link m same order)
  intro via hvia
  rw [← hvia]
  cases via with
  | some rule => simp [Venation.need]
  | none =>
    simp only [Venation.need, ite_true, Option.none_or, Option.map_none, linkOf]
    cases link.target with
    | none =>
      have answer := certainty_problem_spec link.certainty 0#usize link.reason
      rw [zero_val] at answer
      simpa using answer
    | some target =>
      have answer := certainty_problem_spec link.certainty 1#usize link.reason
      rw [one_val] at answer
      simpa using answer

theorem call_problem_spec (items : alloc.vec.Vec graph.Item) (call : graph.Call)
    (m : Venation.Graph) (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.call_problem items call ⦃ r =>
      r.map ruleOf = Venation.callProblem m (callOf call) ⦄ := by
  unfold graph.call_problem Venation.callProblem
  apply WP.spec_bind (all_callable_spec items call.targets m same order)
  intro targets htargets
  simp only [callOf]
  rw [← htargets]
  cases targets
  · simp [Venation.need, ruleOf]
  · simpa [Venation.need, numbersOf] using
      certainty_problem_spec call.certainty (alloc.vec.Vec.len call.targets) call.reason

/-! ## Lists of entries -/

theorem map_drop {l : List α} {f : α → β} {i : Nat} (h : i < l.length) :
    (l.map f).drop i = f l[i] :: (l.map f).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa)]
  simp

theorem map_done {l : List α} {f : α → β} {i : Nat} (h : l.length ≤ i) :
    (l.map f).drop i = [] := by
  simpa using h

theorem first_item_problem_loop_spec (g : graph.Graph) (i : Usize) (order : Ordered g.items) :
    graph.first_item_problem_loop g i ⦃ r =>
      r.map problemOf = Venation.firstProblem.go (Venation.itemProblem (graphOf g)) .item i.val
        ((g.items.val.map itemOf).drop i.val) ⦄ := by
  unfold graph.first_item_problem_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [map_drop (by scalar_tac), Venation.firstProblem.go]
    step as ⟨item, hitem⟩
    rw [← hitem]
    apply WP.spec_bind (item_problem_spec g item order)
    intro found hfound
    rw [← hfound]
    cases found with
    | some rule => simp [problemOf, spotOf]
    | none =>
      step as ⟨next, hnext⟩
      apply WP.spec_mono (first_item_problem_loop_spec g next order)
      intro r hr
      simp [hr, hnext]
  · rw [map_done (by scalar_tac)]
    simp [Venation.firstProblem.go]
termination_by g.items.val.length - i.val
decreasing_by scalar_decr_tac

theorem first_link_problem_loop_spec (items : alloc.vec.Vec graph.Item)
    (links : alloc.vec.Vec graph.Link) (i : Usize) (m : Venation.Graph)
    (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.first_link_problem_loop items links i ⦃ r =>
      r.map problemOf = Venation.firstProblem.go (Venation.linkProblem m) .link i.val
        ((links.val.map linkOf).drop i.val) ⦄ := by
  unfold graph.first_link_problem_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [map_drop (by scalar_tac), Venation.firstProblem.go]
    step as ⟨link, hlink⟩
    rw [← hlink]
    apply WP.spec_bind (link_problem_spec items link m same order)
    intro found hfound
    rw [← hfound]
    cases found with
    | some rule => simp [problemOf, spotOf]
    | none =>
      step as ⟨next, hnext⟩
      apply WP.spec_mono (first_link_problem_loop_spec items links next m same order)
      intro r hr
      simp [hr, hnext]
  · rw [map_done (by scalar_tac)]
    simp [Venation.firstProblem.go]
termination_by links.val.length - i.val
decreasing_by scalar_decr_tac

theorem first_call_problem_loop_spec (items : alloc.vec.Vec graph.Item)
    (calls : alloc.vec.Vec graph.Call) (body i : Usize) (m : Venation.Graph)
    (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.first_call_problem_loop items calls body i ⦃ r =>
      r.map problemOf = Venation.firstProblem.go (Venation.callProblem m) (.call body.val) i.val
        ((calls.val.map callOf).drop i.val) ⦄ := by
  unfold graph.first_call_problem_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [map_drop (by scalar_tac), Venation.firstProblem.go]
    step as ⟨call, hcall⟩
    rw [← hcall]
    apply WP.spec_bind (call_problem_spec items call m same order)
    intro found hfound
    rw [← hfound]
    cases found with
    | some rule => simp [problemOf, spotOf]
    | none =>
      step as ⟨next, hnext⟩
      apply WP.spec_mono (first_call_problem_loop_spec items calls body next m same order)
      intro r hr
      simp [hr, hnext]
  · rw [map_done (by scalar_tac)]
    simp [Venation.firstProblem.go]
termination_by calls.val.length - i.val
decreasing_by scalar_decr_tac

theorem body_problem_spec (items : alloc.vec.Vec graph.Item) (body : graph.Body)
    (position : Usize) (m : Venation.Graph) (same : m.items = items.val.map itemOf)
    (order : Ordered items) :
    graph.body_problem items body position ⦃ r =>
      r.map problemOf =
        if m.has Venation.callable (bodyOf body).owner then
          Venation.firstProblem (Venation.callProblem m) (.call position.val) (bodyOf body).calls
        else some ⟨.bodyWithoutFunction, .body position.val⟩ ⦄ := by
  unfold graph.body_problem
  apply WP.spec_bind (is_callable_spec items body.owner m same order)
  intro good hgood
  simp only [bodyOf, ← hgood]
  cases good
  · simp [problemOf, ruleOf, spotOf]
  · simpa [Venation.firstProblem] using
      first_call_problem_loop_spec items body.calls position 0#usize m same order

theorem first_body_problem_loop_spec (items : alloc.vec.Vec graph.Item)
    (bodies : alloc.vec.Vec graph.Body) (i : Usize) (m : Venation.Graph)
    (same : m.items = items.val.map itemOf) (order : Ordered items) :
    graph.first_body_problem_loop items bodies i ⦃ r =>
      r.map problemOf = Venation.bodiesProblem.go m i.val
        ((bodies.val.map bodyOf).drop i.val) ⦄ := by
  unfold graph.first_body_problem_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [map_drop (by scalar_tac), Venation.bodiesProblem.go]
    step as ⟨body, hbody⟩
    rw [← hbody]
    apply WP.spec_bind (body_problem_spec items body i m same order)
    intro found hfound
    cases found with
    | some problem =>
      simp only [WP.spec_ok]
      rw [hfound]
      split
      · rename_i good
        simp only [good, ite_true] at hfound
        rw [← hfound]
        simp
      · rfl
    | none =>
      step as ⟨next, hnext⟩
      apply WP.spec_mono (first_body_problem_loop_spec items bodies next m same order)
      intro r hr
      split at hfound
      · rename_i good
        simp only [good, ite_true, ← hfound]
        simp [hr, hnext]
      · simp at hfound
  · rw [map_done (by scalar_tac)]
    simp [Venation.bodiesProblem.go]
termination_by bodies.val.length - i.val
decreasing_by scalar_decr_tac

/-! ## The whole check -/

/-- For any input at all, the Rust check finishes with the model's answer. -/
theorem check_spec (g : graph.Graph) :
    graph.check g ⦃ r => r.map problemOf = Venation.check (graphOf g) ⦄ := by
  unfold graph.check Venation.check
  apply WP.spec_bind (first_out_of_order_spec g.items)
  intro disorder hdisorder
  have ids : (graphOf g).items.map (·.id) = g.items.val.map (·.id.val) := by
    simp [graphOf, itemOf]
  rw [ids, ← hdisorder]
  cases disorder with
  | some i => simp [problemOf, ruleOf, spotOf]
  | none =>
    have order : Ordered g.items := Venation.orderProblem_go_none.mp hdisorder.symm
    apply WP.spec_bind (first_item_problem_loop_spec g 0#usize order)
    intro item hitem
    rw [zero_val, List.drop_zero] at hitem
    simp only [Option.map_none, Option.none_or, Venation.firstProblem]
    rw [show (graphOf g).items = g.items.val.map itemOf from rfl, ← hitem]
    cases item with
    | some problem => simp
    | none =>
      apply WP.spec_bind (first_link_problem_loop_spec g.items g.links 0#usize (graphOf g) rfl order)
      intro link hlink
      rw [zero_val, List.drop_zero] at hlink
      rw [show (graphOf g).links = g.links.val.map linkOf from rfl, ← hlink]
      cases link with
      | some problem => simp
      | none =>
        have answer := first_body_problem_loop_spec g.items g.bodies 0#usize (graphOf g) rfl order
        rw [zero_val, List.drop_zero] at answer
        simpa [Venation.bodiesProblem, show (graphOf g).bodies = g.bodies.val.map bodyOf from rfl]
          using answer

/-- The Rust finds no problem exactly when the graph is valid. -/
theorem check_passes_iff_valid (g : graph.Graph) :
    graph.check g ⦃ r => r = none ↔ Venation.Valid (graphOf g) ⦄ := by
  apply WP.spec_mono (check_spec g)
  intro r hr
  rw [← Venation.check_passes_iff_valid, ← hr]
  cases r <;> simp

/-- When the Rust names a problem, the entry it points at does break that rule. -/
theorem check_tells_the_truth (g : graph.Graph) :
    graph.check g ⦃ r => ∀ p ∈ r, (problemOf p).IsReal (graphOf g) ⦄ := by
  apply WP.spec_mono (check_spec g)
  intro r hr p mem
  cases mem
  exact Venation.check_tells_the_truth hr.symm

end VenationVerify
