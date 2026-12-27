import Venation.Theorems
import VenationVerify.Graph

/-!
# `core/src/calls.rs` does what `lean/Venation/Calls.lean` says

In the Rust, a class or function is its position in the program's list. In the model it's an id,
so each one's id here is its position.
-/

open Aeneas Aeneas.Std Result
open VenationCore

namespace VenationVerify

/-! ## Reading the Rust values as the model's -/

def positionsOf (list : alloc.vec.Vec Usize) : List Nat := list.val.map (·.val)

def classOf (id : Nat) (c : calls.Class) : Venation.Class := ⟨id, positionsOf c.bases⟩

def functionOf (id : Nat) (f : calls.Function) : Venation.Function where
  id := id
  owner := f.owner.map (·.val)
  «name» := f.name.val
  params := f.params.val
  suffix := f.suffix.val
  virtual := f.is_virtual
  static := f.is_static

def programOf (p : calls.Program) : Venation.Program where
  classes := p.classes.val.mapIdx classOf
  functions := p.functions.val.mapIdx functionOf
  overridingMakesVirtual := p.overriding_makes_virtual

def foundOf (found : calls.Found) : Venation.Found where
  functions := positionsOf found.functions
  receivers := positionsOf found.receivers
  exact := found.exact
  byEnding := found.by_ending

def reasonOf : calls.Reason → Venation.Reason
  | .Virtual => .virtual
  | .Several => .several
  | .Ending => .ending
  | .Generic => .generic

def answerOf (answer : calls.Answer) : Venation.Answer where
  targets := positionsOf answer.targets
  certainty := certaintyOf answer.certainty
  reason := answer.reason.map reasonOf

/-! ## Lists of positions -/

theorem same_position (a b : Usize) : (a.val == b.val) = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.val ≠ b.val := fun eq => h (UScalar.eq_of_val_eq eq)
    simp [h, this]

theorem positionsOf_drop {list : alloc.vec.Vec Usize} {i : Nat} (h : i < list.val.length) :
    (positionsOf list).drop i = (list.val[i]).val :: (positionsOf list).drop (i + 1) :=
  map_drop h

theorem positionsOf_done {list : alloc.vec.Vec Usize} {i : Nat} (h : list.val.length ≤ i) :
    (positionsOf list).drop i = [] :=
  map_done h

theorem contains_loop_spec (list : alloc.vec.Vec Usize) (wanted i : Usize) :
    calls.contains_loop list wanted i ⦃ b =>
      b = ((positionsOf list).drop i.val).contains wanted.val ⦄ := by
  unfold calls.contains_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [positionsOf_drop (by scalar_tac), List.contains_cons]
    step as ⟨one, hone⟩
    rw [← hone]
    split
    · rename_i eq
      simp [eq]
    · rename_i differs
      have ne : wanted.val ≠ one.val := fun h => differs (UScalar.eq_of_val_eq h.symm)
      step as ⟨next, hnext⟩
      apply WP.spec_mono (contains_loop_spec list wanted next)
      intro r hr
      simp [hr, ne, hnext]
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by list.val.length - i.val
decreasing_by scalar_decr_tac

theorem contains_spec (list : alloc.vec.Vec Usize) (wanted : Usize) :
    calls.contains list wanted ⦃ b => b = (positionsOf list).contains wanted.val ⦄ := by
  have answer := contains_loop_spec list wanted 0#usize
  rw [zero_val, List.drop_zero] at answer
  exact answer

/-! ## Subclasses -/

/-- The class at this position is marked. -/
def Marked (marked : alloc.vec.Vec Bool) (c : Nat) : Prop := marked.val[c]? = some true

/-- One of these bases is `top` or marked. -/
def Leads (bases : alloc.vec.Vec Usize) (top : Nat) (marked : alloc.vec.Vec Bool) : Prop :=
  ∃ base ∈ positionsOf bases, base = top ∨ Marked marked base

theorem leads_to_loop_spec (bases : alloc.vec.Vec Usize) (top : Usize)
    (marked : alloc.vec.Vec Bool) (i : Usize) :
    calls.leads_to_loop bases top marked i ⦃ b => b = true ↔
      ∃ base ∈ (positionsOf bases).drop i.val, base = top.val ∨ Marked marked base ⦄ := by
  unfold calls.leads_to_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [positionsOf_drop (by scalar_tac)]
    simp only [List.mem_cons, exists_eq_or_imp]
    step as ⟨base, hbase⟩
    rw [← hbase]
    split
    · rename_i eq
      simp [eq]
    · rename_i differs
      have ne : base.val ≠ top.val := fun h => differs (UScalar.eq_of_val_eq h)
      split
      · have hlt : base.val < marked.val.length := by scalar_tac
        step as ⟨isMarked, hmarked⟩
        have mark : Marked marked base.val ↔ isMarked = true := by
          simp [Marked, hmarked, hlt]
        split
        · rename_i yes
          simp [mark, yes]
        · rename_i no
          step as ⟨next, hnext⟩
          apply WP.spec_mono (leads_to_loop_spec bases top marked next)
          intro r hr
          rw [hr, hnext]
          simp [ne, mark, no]
      · have out : ¬ Marked marked base.val := by
          have : marked.val.length ≤ base.val := by scalar_tac
          simp [Marked, this]
        step as ⟨next, hnext⟩
        apply WP.spec_mono (leads_to_loop_spec bases top marked next)
        intro r hr
        rw [hr, hnext]
        simp [ne, out]
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by bases.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem leads_to_spec (bases : alloc.vec.Vec Usize) (top : Usize) (marked : alloc.vec.Vec Bool) :
    calls.leads_to bases top marked ⦃ b => b = true ↔ Leads bases top.val marked ⦄ := by
  have answer := leads_to_loop_spec bases top marked 0#usize
  rw [zero_val, List.drop_zero] at answer
  exact answer

def classesOf (classes : alloc.vec.Vec calls.Class) : List Venation.Class :=
  classes.val.mapIdx classOf

/-- Every marked class is below `top`. -/
def Sound (classes : alloc.vec.Vec calls.Class) (top : Nat) (marked : alloc.vec.Vec Bool) : Prop :=
  ∀ c, Marked marked c → Venation.Below (classesOf classes) top c

theorem below_of_leads {classes : alloc.vec.Vec calls.Class} {top : Nat}
    {marked : alloc.vec.Vec Bool} (sound : Sound classes top marked) {i : Nat}
    (h : i < classes.val.length) (leads : Leads classes.val[i].bases top marked) :
    Venation.Below (classesOf classes) top i := by
  have mem : classOf i classes.val[i] ∈ classesOf classes :=
    List.mem_mapIdx.mpr ⟨i, h, rfl⟩
  obtain ⟨base, inBases, is_top | isMarked⟩ := leads
  · subst is_top
    exact .direct (c := classOf i classes.val[i]) mem inBases
  · exact .further (c := classOf i classes.val[i]) (sound base isMarked) mem inBases

/-- How many classes aren't marked yet. -/
def left (marked : alloc.vec.Vec Bool) : Nat := marked.val.count false

/-- One pass marks only classes below `top`. If it marks none, there are none left to mark. -/
theorem mark_more_loop_spec (classes : alloc.vec.Vec calls.Class) (top : Usize)
    (marked : alloc.vec.Vec Bool) (more : Bool) (i : Usize)
    (length : marked.val.length = classes.val.length) (sound : Sound classes top.val marked) :
    calls.mark_more_loop classes top marked more i ⦃ (r : Bool × alloc.vec.Vec Bool) =>
      r.2.val.length = classes.val.length ∧ Sound classes top.val r.2 ∧
      left r.2 ≤ left marked ∧
      (r.1 = true → more = true ∨ left r.2 < left marked) ∧
      (r.1 = false → more = false ∧ r.2 = marked ∧
        ∀ j, i.val ≤ j → (h : j < classes.val.length) →
          Leads classes.val[j].bases top.val marked → Marked marked j) ⦄ := by
  unfold calls.mark_more_loop
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · have hi : i.val < classes.val.length := by scalar_tac
    split
    · step as ⟨isMarked, hmarked⟩
      split
      · rename_i yes
        have here : Marked marked i.val := by
          simp [Marked, ← hmarked, yes, length, hi]
        step as ⟨next, hnext⟩
        apply WP.spec_mono (mark_more_loop_spec classes top marked more next length sound)
        rintro ⟨r1, r2⟩ ⟨a, b, c, d, e⟩
        refine ⟨a, b, c, d, fun no => ?_⟩
        obtain ⟨e1, e2, e3⟩ := e no
        refine ⟨e1, e2, fun j hj h leads => ?_⟩
        by_cases same : j = i.val
        · subst same; exact here
        · exact e3 j (by omega) h leads
      · rename_i no
        step as ⟨c, hc⟩
        apply WP.spec_bind (leads_to_spec c.bases top marked)
        intro leads hleads
        rw [hc] at hleads
        cases leads
        · simp only [Bool.false_eq_true, ite_false]
          step as ⟨next, hnext⟩
          apply WP.spec_mono (mark_more_loop_spec classes top marked more next length sound)
          rintro ⟨r1, r2⟩ ⟨a, b, c, d, e⟩
          refine ⟨a, b, c, d, fun no => ?_⟩
          obtain ⟨e1, e2, e3⟩ := e no
          refine ⟨e1, e2, fun j hj h leads => ?_⟩
          by_cases same : j = i.val
          · subst same; exact absurd (hleads.mpr leads) (by simp)
          · exact e3 j (by omega) h leads
        · simp only [ite_true]
          step as ⟨old, hold, hback⟩
          obtain ⟨was_, back⟩ := old
          simp only at hold hback
          step as ⟨next, hnext⟩
          have hi' : i.val < marked.val.length := by omega
          have was : marked.val[i.val] = false := by rw [← hmarked]; simpa using no
          have now : (back true).val = marked.val.set i.val true := by simp [hback]
          have length' : (back true).val.length = classes.val.length := by simp [now, length]
          have sound' : Sound classes top.val (back true) := by
            intro j hj
            simp only [Marked, now, List.getElem?_set] at hj
            split at hj
            · rename_i same
              subst same
              exact below_of_leads sound hi (hleads.mp rfl)
            · exact sound j hj
          have less : left (back true) < left marked := by
            have some_ : 0 < marked.val.count false :=
              List.count_pos_iff.mpr (was ▸ List.getElem_mem hi')
            have one_less : (marked.val.set i.val true).count false =
                marked.val.count false - 1 := by
              rw [List.count_set hi']; simp [was]
            simp only [left, now, one_less]
            omega
          apply WP.spec_mono (mark_more_loop_spec classes top (back true) true next length' sound')
          rintro ⟨r1, r2⟩ ⟨a, b, c, d, e⟩
          exact ⟨a, b, by omega, fun _ => .inr (by omega), fun no => absurd (e no).1 (by simp)⟩
    · scalar_tac
  · simp only [WP.spec_ok]
    refine ⟨length, sound, Nat.le_refl _, fun h => .inl h, fun h => ⟨h, by trivial, ?_⟩⟩
    intro j hj h
    scalar_tac
termination_by classes.val.length - i.val
decreasing_by all_goals (have := one_val; omega)

/-- Every class with a base that's `top` or marked is marked too. -/
def Closed (classes : alloc.vec.Vec calls.Class) (top : Nat) (marked : alloc.vec.Vec Bool) :
    Prop :=
  ∀ j, (h : j < classes.val.length) → Leads classes.val[j].bases top marked → Marked marked j

theorem mark_below_loop_spec (classes : alloc.vec.Vec calls.Class) (top : Usize)
    (marked : alloc.vec.Vec Bool) (more : Bool)
    (length : marked.val.length = classes.val.length) (sound : Sound classes top.val marked)
    (done : more = false → Closed classes top.val marked) :
    calls.mark_below_loop classes top marked more ⦃ r =>
      Sound classes top.val r ∧ Closed classes top.val r ⦄ := by
  unfold calls.mark_below_loop
  split
  · rename_i yes
    apply WP.spec_bind (mark_more_loop_spec classes top marked false 0#usize length sound)
    rintro ⟨more', marked'⟩ ⟨length', sound', fewer, less, none_⟩
    simp only at length' sound' fewer less none_ ⊢
    have done' : more' = false → Closed classes top.val marked' := by
      intro no
      obtain ⟨_, same, all⟩ := none_ no
      subst same
      exact fun j h => all j (by simp) h
    exact mark_below_loop_spec classes top marked' more' length' sound' done'
  · rename_i no
    simp only [WP.spec_ok]
    exact ⟨sound, done (by simpa using no)⟩
termination_by left marked + (if more then 1 else 0)
decreasing_by
  have yes : more = true := by assumption
  subst yes
  cases more'
  · simp; omega
  · have := (less rfl).resolve_left (by simp)
    simp; omega

theorem none_marked_loop_spec (count : Usize) (marked : alloc.vec.Vec Bool) (i : Usize)
    (sofar : marked.val = List.replicate i.val false) (le : i.val ≤ count.val) :
    calls.none_marked_loop count marked i ⦃ r => r.val = List.replicate count.val false ⦄ := by
  unfold calls.none_marked_loop
  split
  · have hlen : marked.val.length = i.val := by simp [sofar]
    step as ⟨marked', hmarked'⟩
    step as ⟨next, hnext⟩
    apply none_marked_loop_spec count marked' next _ (by scalar_tac)
    rw [hmarked', sofar, hnext, List.replicate_succ']
  · have : i.val = count.val := by scalar_tac
    simp [sofar, this]
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- It ends, even if classes inherit from each other in a circle, and marks exactly the classes
below `top`. -/
theorem mark_below_spec (classes : alloc.vec.Vec calls.Class) (top : Usize) :
    calls.mark_below classes top ⦃ marked =>
      ∀ c, Marked marked c ↔ Venation.Below (classesOf classes) top.val c ⦄ := by
  unfold calls.mark_below
  apply WP.spec_bind (none_marked_loop_spec _ _ 0#usize (by simp) (by simp))
  intro marked hmarked
  have none_ : ∀ c, ¬ Marked marked c := by
    intro c h
    simp only [Marked, hmarked, List.getElem?_replicate] at h
    split at h <;> simp at h
  apply WP.spec_mono (mark_below_loop_spec classes top marked true (by simp [hmarked])
    (fun c h => absurd h (none_ c)) (by simp))
  rintro r ⟨sound, closed⟩ c
  refine ⟨sound c, fun below => ?_⟩
  induction below with
  | direct mem base =>
    obtain ⟨j, h, rfl⟩ := List.mem_mapIdx.mp mem
    exact closed j h ⟨_, base, .inl rfl⟩
  | further _ mem base marked =>
    obtain ⟨j, h, rfl⟩ := List.mem_mapIdx.mp mem
    exact closed j h ⟨_, base, .inr marked⟩

theorem is_marked_spec (marked : alloc.vec.Vec Bool) (c : Usize) :
    calls.is_marked marked c ⦃ b => b = true ↔ Marked marked c.val ⦄ := by
  unfold calls.is_marked
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hlt : c.val < marked.val.length := by scalar_tac
    step as ⟨b, hb⟩
    simp [Marked, hb, hlt]
  · have : marked.val.length ≤ c.val := by scalar_tac
    simp [Marked, this]

theorem is_below_spec (classes : alloc.vec.Vec calls.Class) (f : calls.Function) (top : Usize)
    (id : Nat) (m : Venation.Program) (same : m.classes = classesOf classes) :
    calls.is_below classes f top ⦃ b => b = (functionOf id f).isBelow m top.val ⦄ := by
  unfold calls.is_below
  have meaning := Venation.isBelow_iff (p := m) (f := functionOf id f) (top := top.val)
  rw [same] at meaning
  cases howner : f.owner with
  | none =>
    simp only [WP.spec_ok]
    rw [Bool.eq_iff_iff, meaning]
    simp [functionOf, howner]
  | some owner =>
    simp only [functionOf, howner, Option.map_some, Option.mem_some_iff, exists_eq_left'] at meaning
    simp only
    split
    · rename_i eq
      simp only [WP.spec_ok]
      rw [Bool.eq_iff_iff]
      simp only [functionOf, howner, Option.map_some]
      rw [meaning]
      simp [eq]
    · rename_i differs
      have ne : owner.val ≠ top.val := fun h => differs (UScalar.eq_of_val_eq h)
      apply WP.spec_bind (mark_below_spec classes top)
      intro marked hmarked
      apply WP.spec_mono (is_marked_spec marked owner)
      intro b hb
      rw [Bool.eq_iff_iff, hb, hmarked]
      simp only [functionOf, howner, Option.map_some]
      rw [meaning]
      simp [ne]

theorem is_below_any_loop_spec (classes : alloc.vec.Vec calls.Class) (f : calls.Function)
    (tops : alloc.vec.Vec Usize) (i : Usize) (id : Nat) (m : Venation.Program)
    (same : m.classes = classesOf classes) :
    calls.is_below_any_loop classes f tops i ⦃ b =>
      b = ((positionsOf tops).drop i.val).any ((functionOf id f).isBelow m) ⦄ := by
  unfold calls.is_below_any_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [positionsOf_drop (by scalar_tac), List.any_cons]
    step as ⟨top, htop⟩
    rw [← htop]
    apply WP.spec_bind (is_below_spec classes f top id m same)
    intro found hfound
    rw [← hfound]
    cases found
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨next, hnext⟩
      apply WP.spec_mono (is_below_any_loop_spec classes f tops next id m same)
      intro r hr
      simp [hr, hnext]
    · simp
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by tops.val.length - i.val
decreasing_by scalar_decr_tac

/-! ## Virtual methods -/

theorem overrides_spec (f base : calls.Function) (i j : Nat) :
    calls.overrides f base ⦃ b => b = (functionOf i f).overrides (functionOf j base) ⦄ := by
  unfold calls.overrides
  simp only [Venation.Function.overrides, functionOf, same_position]
  split
  · split <;> simp_all
  · simp_all

def functionsOf (functions : alloc.vec.Vec calls.Function) : List Venation.Function :=
  functions.val.mapIdx functionOf

theorem functionsOf_drop {functions : alloc.vec.Vec calls.Function} {i : Nat}
    (h : i < functions.val.length) :
    (functionsOf functions).drop i =
      functionOf i functions.val[i] :: (functionsOf functions).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [functionsOf])]
  simp [functionsOf]

theorem functionsOf_done {functions : alloc.vec.Vec calls.Function} {i : Nat}
    (h : functions.val.length ≤ i) : (functionsOf functions).drop i = [] := by
  simpa [functionsOf] using h

theorem overrides_virtual_loop_spec (p : calls.Program) (f : calls.Function) (i : Usize)
    (id : Nat) :
    calls.overrides_virtual_loop p f i ⦃ b =>
      b = ((functionsOf p.functions).drop i.val).any fun base =>
        base.virtual && (functionOf id f).overrides base &&
          base.owner.any ((functionOf id f).isBelow (programOf p)) ⦄ := by
  unfold calls.overrides_virtual_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · rw [functionsOf_drop (by scalar_tac), List.any_cons]
    step as ⟨base, hbase⟩
    rw [← hbase]
    have skip : (∀ next : Usize, next.val = i.val + 1 →
        calls.overrides_virtual_loop p f next ⦃ b =>
          b = ((functionsOf p.functions).drop (i.val + 1)).any fun base =>
            base.virtual && (functionOf id f).overrides base &&
              base.owner.any ((functionOf id f).isBelow (programOf p)) ⦄) := by
      intro next hnext
      rw [← hnext]
      exact overrides_virtual_loop_spec p f next id
    split
    · rename_i isVirtual
      apply WP.spec_bind (overrides_spec f base id i.val)
      intro over hover
      rw [← hover]
      cases over
      · simp only [Bool.false_eq_true, ite_false]
        step as ⟨next, hnext⟩
        apply WP.spec_mono (skip next hnext)
        intro r hr
        simp [hr]
      · simp only [ite_true]
        cases howner : base.owner with
        | none =>
          simp only
          step as ⟨next, hnext⟩
          apply WP.spec_mono (skip next hnext)
          intro r hr
          simp [hr, functionOf, howner]
        | some top =>
          simp only
          apply WP.spec_bind (is_below_spec p.classes f top id (programOf p) rfl)
          intro found hfound
          cases found
          · simp only [Bool.false_eq_true, ite_false]
            step as ⟨next, hnext⟩
            apply WP.spec_mono (skip next hnext)
            intro r hr
            rw [hr]
            have : (functionOf i.val base).owner = some top.val := by simp [functionOf, howner]
            simp [this, ← hfound]
          · simp only [ite_true, WP.spec_ok]
            have : (functionOf i.val base).owner = some top.val := by simp [functionOf, howner]
            simp [this, ← hfound, show (functionOf i.val base).virtual = true from isVirtual]
    · rename_i notVirtual
      step as ⟨next, hnext⟩
      apply WP.spec_mono (skip next hnext)
      intro r hr
      have : (functionOf i.val base).virtual = false := by simpa [functionOf] using notVirtual
      simp [hr, this]
  · rw [functionsOf_done (by scalar_tac)]
    simp
termination_by p.functions.val.length - i.val
decreasing_by scalar_decr_tac

theorem is_virtual_spec (p : calls.Program) (f : calls.Function) (id : Nat) :
    calls.is_virtual p f ⦃ b => b = (functionOf id f).isVirtual (programOf p) ⦄ := by
  unfold calls.is_virtual
  have answer := overrides_virtual_loop_spec p f 0#usize id
  rw [zero_val, List.drop_zero] at answer
  have v : (functionOf id f).virtual = f.is_virtual := rfl
  have s : (functionOf id f).static = f.is_static := rfl
  have o : (programOf p).overridingMakesVirtual = p.overriding_makes_virtual := rfl
  simp only [Venation.Function.isVirtual, v, s, o]
  cases f.is_virtual <;> cases p.overriding_makes_virtual <;> cases f.is_static <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok, Bool.true_or, Bool.false_or,
      Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true]
  exact answer

/-! ## The decision -/

/-- A list of positions that stands for some of the program's functions. -/
structure StandsFor (p : calls.Program) (positions : alloc.vec.Vec Usize)
    (functions : List Venation.Function) : Prop where
  ids : positionsOf positions = functions.map (·.id)
  real : ∀ f ∈ functions, f ∈ functionsOf p.functions

/-- The function at each of those positions. -/
theorem StandsFor.at {p : calls.Program} {positions : alloc.vec.Vec Usize}
    {functions : List Venation.Function} (stands : StandsFor p positions functions) {i : Nat}
    (h : i < positions.val.length) :
    ∃ (inside : (positions.val[i]).val < p.functions.val.length),
      functions.drop i =
        functionOf (positions.val[i]).val p.functions.val[(positions.val[i]).val] ::
          functions.drop (i + 1) := by
  have length : positions.val.length = functions.length := by
    simpa [positionsOf] using congrArg List.length stands.ids
  have h' : i < functions.length := by omega
  have id : (positions.val[i]).val = functions[i].id := by
    have := congrArg (·[i]?) stands.ids
    simpa [positionsOf, h, h'] using this
  obtain ⟨j, hj, eq⟩ := List.mem_mapIdx.mp (stands.real _ (List.getElem_mem h'))
  have : functions[i].id = j := by rw [← eq]; rfl
  rw [this] at id
  subst id
  exact ⟨hj, by rw [List.drop_eq_getElem_cons h', ← eq]⟩

theorem StandsFor.done {p : calls.Program} {positions : alloc.vec.Vec Usize}
    {functions : List Venation.Function} (stands : StandsFor p positions functions) {i : Nat}
    (h : positions.val.length ≤ i) : functions.drop i = [] := by
  have : positions.val.length = functions.length := by
    simpa [positionsOf] using congrArg List.length stands.ids
  simp; omega

theorem any_virtual_loop_spec (p : calls.Program) (positions : alloc.vec.Vec Usize) (i : Usize)
    (functions : List Venation.Function) (stands : StandsFor p positions functions) :
    calls.any_virtual_loop p positions i ⦃ b =>
      b = (functions.drop i.val).any (·.isVirtual (programOf p)) ⦄ := by
  unfold calls.any_virtual_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · obtain ⟨inside, here⟩ := stands.at (i := i.val) (by scalar_tac)
    rw [here, List.any_cons]
    step as ⟨position, hposition⟩
    simp only [← hposition] at inside ⊢
    split
    · step as ⟨f, hf⟩
      rw [← hf]
      apply WP.spec_bind (is_virtual_spec p f position.val)
      intro found hfound
      rw [← hfound]
      cases found
      · simp only [Bool.false_eq_true, ite_false]
        step as ⟨next, hnext⟩
        apply WP.spec_mono (any_virtual_loop_spec p positions next functions stands)
        intro r hr
        simp [hr, hnext]
      · simp
    · scalar_tac
  · rw [stands.done (by scalar_tac)]
    simp
termination_by positions.val.length - i.val
decreasing_by scalar_decr_tac

theorem overrides_any_loop_spec (p : calls.Program) (f : calls.Function)
    (positions : alloc.vec.Vec Usize) (i : Usize) (id : Nat)
    (functions : List Venation.Function) (stands : StandsFor p positions functions) :
    calls.overrides_any_loop p f positions i ⦃ b =>
      b = (functions.drop i.val).any (functionOf id f).overrides ⦄ := by
  unfold calls.overrides_any_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · obtain ⟨inside, here⟩ := stands.at (i := i.val) (by scalar_tac)
    rw [here, List.any_cons]
    step as ⟨position, hposition⟩
    simp only [← hposition] at inside ⊢
    split
    · step as ⟨base, hbase⟩
      rw [← hbase]
      apply WP.spec_bind (overrides_spec f base id position.val)
      intro found hfound
      rw [← hfound]
      cases found
      · simp only [Bool.false_eq_true, ite_false]
        step as ⟨next, hnext⟩
        apply WP.spec_mono (overrides_any_loop_spec p f positions next id functions stands)
        intro r hr
        simp [hr, hnext]
      · simp
    · scalar_tac
  · rw [stands.done (by scalar_tac)]
    simp
termination_by positions.val.length - i.val
decreasing_by scalar_decr_tac

/-- What a loop has collected so far, if it takes the functions that pass a test. -/
def Collected (p : calls.Program) (test : Venation.Function → Bool)
    (out : alloc.vec.Vec Usize) (i : Nat) : Prop :=
  positionsOf out = (((functionsOf p.functions).take i).filter test).map (·.id)

theorem Collected.room {p : calls.Program} {test : Venation.Function → Bool}
    {out : alloc.vec.Vec Usize} {i : Nat} (sofar : Collected p test out i) :
    out.val.length ≤ i := by
  have := congrArg List.length sofar
  simp only [positionsOf, List.length_map] at this
  rw [this]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem Collected.next {p : calls.Program} {test : Venation.Function → Bool}
    {out out' : alloc.vec.Vec Usize} {i : Usize} (sofar : Collected p test out i.val)
    (h : i.val < p.functions.val.length)
    (new : out'.val = if test (functionOf i.val p.functions.val[i.val]) then out.val ++ [i]
      else out.val) :
    Collected p test out' (i.val + 1) := by
  have grow : (functionsOf p.functions).take (i.val + 1) =
      (functionsOf p.functions).take i.val ++ [functionOf i.val p.functions.val[i.val]] := by
    rw [List.take_add_one]
    simp [functionsOf, h]
  unfold Collected at sofar ⊢
  rw [grow, List.filter_append, List.map_append, ← sofar]
  simp only [positionsOf, new]
  split
  · rename_i yes
    rw [List.filter_cons_of_pos yes]
    simp [functionOf]
  · rename_i no; simp [no]

theorem Collected.all {p : calls.Program} {test : Venation.Function → Bool}
    {out : alloc.vec.Vec Usize} {i : Nat} (sofar : Collected p test out i)
    (h : p.functions.val.length ≤ i) :
    StandsFor p out ((functionsOf p.functions).filter test) := by
  unfold Collected at sofar
  rw [List.take_of_length_le (by simpa [functionsOf])] at sofar
  exact ⟨sofar, fun f mem => (List.mem_filter.mp mem).1⟩

theorem named_loop_spec (p : calls.Program) (found : calls.Found) (out : alloc.vec.Vec Usize)
    (i : Usize)
    (sofar : Collected p (fun f => (foundOf found).functions.contains f.id) out i.val) :
    calls.named_loop p found out i ⦃ r =>
      StandsFor p r (Venation.named (programOf p) (foundOf found)) ⦄ := by
  unfold calls.named_loop
  dsimp only
  split
  · have hi : i.val < p.functions.val.length := by scalar_tac
    have room := sofar.room
    apply WP.spec_bind (contains_spec found.functions i)
    intro has hhas
    cases has
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨next, hnext⟩
      apply named_loop_spec p found out next
      rw [hnext]
      exact sofar.next hi (by simp only [functionOf, foundOf, ← hhas]; simp)
    · simp only [ite_true]
      step as ⟨out', hout'⟩
      step as ⟨next, hnext⟩
      apply named_loop_spec p found out' next
      rw [hnext]
      exact sofar.next hi (by simp only [functionOf, foundOf, ← hhas]; simp [hout'])
  · simp only [WP.spec_ok]
    exact sofar.all (by scalar_tac)
termination_by p.functions.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem named_spec (p : calls.Program) (found : calls.Found) :
    calls.named p found ⦃ r =>
      StandsFor p r (Venation.named (programOf p) (foundOf found)) ⦄ :=
  named_loop_spec p found _ 0#usize (by simp [Collected, positionsOf])

/-- The model's test for a method that may run instead. -/
def Instead (p : calls.Program) (found : calls.Found) (f : Venation.Function) : Bool :=
  !(foundOf found).functions.contains f.id &&
    (Venation.named (programOf p) (foundOf found)).any f.overrides &&
    (foundOf found).receivers.any (f.isBelow (programOf p))

theorem runs_instead_spec (p : calls.Program) (found : calls.Found)
    (direct : alloc.vec.Vec Usize) (position : Usize)
    (stands : StandsFor p direct (Venation.named (programOf p) (foundOf found)))
    (h : position.val < p.functions.val.length) :
    calls.runs_instead p found direct position ⦃ b =>
      b = Instead p found (functionOf position.val p.functions.val[position.val]) ⦄ := by
  unfold calls.runs_instead Instead
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (contains_spec found.functions position)
  intro has hhas
  have id : (functionOf position.val p.functions.val[position.val]).id = position.val := rfl
  have fs : (foundOf found).functions = positionsOf found.functions := rfl
  rw [id, fs, ← hhas]
  cases has
  · simp only [Bool.false_eq_true, ite_false]
    step as ⟨f, hf⟩
    rw [← hf]
    have over := overrides_any_loop_spec p f direct 0#usize position.val _ stands
    rw [zero_val, List.drop_zero] at over
    apply WP.spec_bind over
    intro any hany
    rw [← hany]
    cases any
    · simp
    · have below := is_below_any_loop_spec p.classes f found.receivers 0#usize position.val
        (programOf p) rfl
      rw [zero_val, List.drop_zero] at below
      simpa [foundOf] using below
  · simp

theorem with_instead_loop_spec (p : calls.Program) (found : calls.Found)
    (direct instead : alloc.vec.Vec Usize) (i : Usize)
    (stands : StandsFor p direct (Venation.named (programOf p) (foundOf found)))
    (sofar : Collected p (Instead p found) instead i.val) :
    calls.with_instead_loop p found direct instead i ⦃ r =>
      StandsFor p r (Venation.instead (programOf p) (foundOf found)) ⦄ := by
  unfold calls.with_instead_loop
  dsimp only
  split
  · have hi : i.val < p.functions.val.length := by scalar_tac
    have room := sofar.room
    apply WP.spec_bind (runs_instead_spec p found direct i stands hi)
    intro runs hruns
    cases runs
    · simp only [Bool.false_eq_true, ite_false]
      step as ⟨next, hnext⟩
      apply with_instead_loop_spec p found direct instead next stands
      rw [hnext]
      exact sofar.next hi (by simp [← hruns])
    · simp only [ite_true]
      step as ⟨instead', hinstead'⟩
      step as ⟨next, hnext⟩
      apply with_instead_loop_spec p found direct instead' next stands
      rw [hnext]
      exact sofar.next hi (by simp [← hruns, hinstead'])
  · simp only [WP.spec_ok]
    exact sofar.all (by scalar_tac)
termination_by p.functions.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem join_loop_spec (second out : alloc.vec.Vec Usize) (i : Usize)
    (room : out.val.length + (second.val.length - i.val) ≤ Usize.max) :
    calls.join_loop second out i ⦃ r =>
      positionsOf r = positionsOf out ++ (positionsOf second).drop i.val ⦄ := by
  unfold calls.join_loop
  simp only [alloc.vec.Vec.index_slice_index]
  split
  · have hi : i.val < second.val.length := by scalar_tac
    rw [positionsOf_drop hi]
    step as ⟨one, hone⟩
    rw [← hone]
    step as ⟨out', hout'⟩
    step as ⟨next, hnext⟩
    apply WP.spec_mono (join_loop_spec second out' next (by simp [hout']; omega))
    intro r hr
    rw [hr, hnext]
    simp [positionsOf, hout']
  · rw [positionsOf_done (by scalar_tac)]
    simp
termination_by second.val.length - i.val
decreasing_by scalar_decr_tac

/-- Two tests that never both pass take no more than the whole list. -/
theorem apart {l : List α} {a b : α → Bool} (h : ∀ x, a x = true → b x = false) :
    (l.filter a).length + (l.filter b).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases ha : a x
    · cases hb : b x <;> simp [ha, hb] <;> omega
    · simp [ha, h x ha]; omega

theorem StandsFor.length {p : calls.Program} {positions : alloc.vec.Vec Usize}
    {functions : List Venation.Function} (stands : StandsFor p positions functions) :
    positions.val.length = functions.length := by
  simpa [positionsOf] using congrArg List.length stands.ids

theorem with_instead_spec (p : calls.Program) (found : calls.Found)
    (direct : alloc.vec.Vec Usize)
    (stands : StandsFor p direct (Venation.named (programOf p) (foundOf found))) :
    calls.with_instead p found direct ⦃ r =>
      positionsOf r = (Venation.named (programOf p) (foundOf found)).map (·.id) ++
        (Venation.instead (programOf p) (foundOf found)).map (·.id) ⦄ := by
  unfold calls.with_instead
  apply WP.spec_bind (with_instead_loop_spec p found direct _ 0#usize stands
    (by simp [Collected, positionsOf]))
  intro instead hinstead
  have few : (Venation.named (programOf p) (foundOf found)).length +
      (Venation.instead (programOf p) (foundOf found)).length ≤ p.functions.val.length := by
    refine Nat.le_trans (apart (l := (programOf p).functions) ?_) (by simp [programOf])
    intro f yes
    simp only [yes, Bool.not_true, Bool.false_and]
  have room : direct.val.length + instead.val.length ≤ Usize.max := by
    rw [stands.length, hinstead.length]
    have := p.functions.property
    scalar_tac
  apply WP.spec_mono (join_loop_spec instead direct 0#usize (by simpa using room))
  intro r hr
  rw [hr, zero_val, List.drop_zero, stands.ids, hinstead.ids]

/-- For any input at all, the Rust finishes with the model's answer. -/
theorem decide_call_spec (p : calls.Program) (found : calls.Found) :
    calls.decide_call p found ⦃ answer =>
      answerOf answer = Venation.decideCall (programOf p) (foundOf found) ⦄ := by
  unfold calls.decide_call Venation.decideCall
  apply WP.spec_bind (named_spec p found)
  intro direct stands
  have length := stands.length
  have ids := stands.ids
  have virtual := any_virtual_loop_spec p direct 0#usize _ stands
  rw [zero_val, List.drop_zero] at virtual
  generalize hnamed : Venation.named (programOf p) (foundOf found) = named at *
  have empty : named.map (·.id) = [] ↔ direct.val.length = 0 := by simp [length]
  have several : (named.map (·.id)).length = direct.val.length := by simp [length]
  have byEnding : (foundOf found).byEnding = found.by_ending := rfl
  have exact_ : (foundOf found).exact = found.exact := rfl
  simp only [exact_, byEnding, several]
  split
  · rename_i none_
    have : direct.val.length = 0 := by scalar_tac
    simp [empty.mpr this, answerOf, certaintyOf, ids]
  · rename_i some_
    have : ¬ direct.val.length = 0 := by scalar_tac
    rw [ite_eq_right (fun h => this (empty.mp h))]
    -- What's left once no other method can run instead
    have rest : ∀ b : Bool, b = false → ((
        if alloc.vec.Vec.len direct > 1#usize then
          ok ({ targets := direct, certainty := .Guessed, reason := some .Several } : calls.Answer)
        else if found.by_ending then
          ok { targets := direct, certainty := .Guessed, reason := some .Ending }
        else ok { targets := direct, certainty := .Certain, reason := none }) ⦃ answer =>
          answerOf answer = if b = true then
              ⟨named.map (·.id) ++ (Venation.instead (programOf p) (foundOf found)).map (·.id),
                .guessed, some .virtual⟩
            else if 1 < direct.val.length then ⟨named.map (·.id), .guessed, some .several⟩
            else if found.by_ending then ⟨named.map (·.id), .guessed, some .ending⟩
            else ⟨named.map (·.id), .certain, none⟩ ⦄) := by
      intro b no
      simp only [no, Bool.false_eq_true, ite_false]
      split
      · rename_i many
        have : 1 < direct.val.length := by scalar_tac
        simp [this, answerOf, certaintyOf, reasonOf, ids]
      · rename_i one
        have : ¬ 1 < direct.val.length := by scalar_tac
        simp only [this, ite_false]
        split
        · rename_i yes
          simp [answerOf, certaintyOf, reasonOf, ids]
        · rename_i no
          simp [answerOf, certaintyOf, ids]
    split
    · rename_i isExact
      exact rest _ (by simp [isExact])
    · rename_i notExact
      apply WP.spec_bind virtual
      intro any hany
      rw [← hany]
      cases any
      · exact rest _ (by simp)
      · simp only [ite_true]
        apply WP.spec_bind (with_instead_spec p found direct (by rw [hnamed]; exact stands))
        intro targets htargets
        simp [notExact, answerOf, certaintyOf, reasonOf, htargets, hnamed]

/-- The Rust decides a link as the model does, for any classes that the name led to. -/
theorem decide_link_spec (count : Usize) (generic byEnding : Bool) (classes : List Nat)
    (same : classes.length = count.val) :
    calls.decide_link count generic byEnding ⦃ r =>
      (certaintyOf r.1, r.2.map reasonOf) =
        Venation.decideLink { classes, generic, byEnding } ⦄ := by
  unfold calls.decide_link Venation.decideLink
  have empty : classes = [] ↔ count.val = 0 := by rw [← same]; simp
  split
  · rename_i none_
    simp [empty.mpr (by simp [none_]), certaintyOf]
  · rename_i some_
    have : ¬ count.val = 0 := by scalar_tac
    simp only [empty, this, ite_false, same]
    split
    · simp [certaintyOf, reasonOf]
    · split
      · rename_i many
        have : 1 < count.val := by scalar_tac
        simp [this, certaintyOf, reasonOf]
      · rename_i one
        have : ¬ 1 < count.val := by scalar_tac
        simp only [this, ite_false]
        split <;> simp [certaintyOf, reasonOf]

/-! ## What follows, about the Rust itself

These are statements 2 and 3 of the spec.
-/

/-- A certain call has one target, found by its full name. If that can be replaced in a
subclass, then the code named that exact method. -/
theorem certain_call (p : calls.Program) (found : calls.Found) :
    calls.decide_call p found ⦃ answer => certaintyOf answer.certainty = .certain →
      ∃ f ∈ (programOf p).functions, positionsOf answer.targets = [f.id] ∧
        f.id ∈ positionsOf found.functions ∧ found.by_ending = false ∧
        (found.exact = true ∨ f.isVirtual (programOf p) = false) ⦄ := by
  apply WP.spec_mono (decide_call_spec p found)
  intro answer same certain
  have h : (Venation.decideCall (programOf p) (foundOf found)).certainty = .certain := by
    rw [← same]; exact certain
  have := Venation.certain_call h
  rw [← same] at this
  exact this

/-- A certain link has one target, found by its full name and not through a generic type. -/
theorem certain_link (count : Usize) (generic byEnding : Bool) :
    calls.decide_link count generic byEnding ⦃ r => certaintyOf r.1 = .certain →
      count.val = 1 ∧ generic = false ∧ byEnding = false ⦄ := by
  apply WP.spec_mono (decide_link_spec count generic byEnding (List.replicate count.val 0) (by simp))
  intro r same certain
  have h : (Venation.decideLink
      { classes := List.replicate count.val 0, generic, byEnding }).1 = .certain := by
    rw [← same]; exact certain
  obtain ⟨c, one, isGeneric, ending⟩ := Venation.certain_link h
  exact ⟨by simpa using congrArg List.length one, isGeneric, ending⟩

/-- A guessed virtual call lists what the name led to, and every method in a class below that
may run instead, and nothing else. -/
theorem virtual_guess (p : calls.Program) (found : calls.Found) :
    calls.decide_call p found ⦃ answer => answer.reason.map reasonOf = some .virtual →
      ∀ id, id ∈ positionsOf answer.targets ↔
        ∃ f ∈ (programOf p).functions, f.id = id ∧
          (id ∈ positionsOf found.functions ∨
            (∃ base ∈ (programOf p).functions,
              base.id ∈ positionsOf found.functions ∧ f.overrides base) ∧
            ∃ top ∈ positionsOf found.receivers, ∃ c ∈ f.owner,
              Venation.Below (programOf p).classes top c ∧ c ≠ top) ⦄ := by
  apply WP.spec_mono (decide_call_spec p found)
  intro answer same virtual id
  have h : (Venation.decideCall (programOf p) (foundOf found)).reason = some .virtual := by
    rw [← same]; exact virtual
  have := Venation.virtual_guess h id
  rw [← same] at this
  exact this

/-- Every answer has the number of targets, and the reason, that `check` asks for. -/
theorem call_passes_the_check (p : calls.Program) (found : calls.Found) :
    calls.decide_call p found ⦃ answer =>
      Venation.CertaintyOk (certaintyOf answer.certainty) (positionsOf answer.targets).length
        answer.reason.isSome ⦄ := by
  apply WP.spec_mono (decide_call_spec p found)
  intro answer same
  have := Venation.call_passes_the_check (programOf p) (foundOf found)
  rw [← same] at this
  simpa [answerOf] using this

/-- No target is listed twice. -/
theorem targets_listed_once (p : calls.Program) (found : calls.Found) :
    calls.decide_call p found ⦃ answer => (positionsOf answer.targets).Nodup ⦄ := by
  apply WP.spec_mono (decide_call_spec p found)
  intro answer same
  have order : Venation.InOrder ((programOf p).functions.map (·.id)) := by
    have : (programOf p).functions.map (·.id) = List.range p.functions.val.length := by
      apply List.ext_getElem <;> simp [programOf, functionOf]
    rw [this]
    exact List.pairwise_lt_range
  have := Venation.targets_listed_once (found := foundOf found) order
  rw [← same] at this
  exact this

end VenationVerify
