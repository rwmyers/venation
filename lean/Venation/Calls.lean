import Venation.Graph

/-!
# Which targets a call gets, and whether that's certain

The name lookup comes first. It says which methods a call's name led to, on which classes, and
how. This decides the rest. Classes, functions and names are numbers, as in `Graph.lean`.
-/

namespace Venation

structure Class where
  id : Nat
  /-- The project classes it inherits from or implements. -/
  bases : List Nat := []
deriving Repr

/-- A method, or a function outside any class. -/
structure Function where
  id : Nat
  owner : Option Nat := none
  name : Nat
  /-- How many parameters it has. -/
  params : Nat := 0
  /-- What else tells it from another method, such as C++'s `const`. -/
  suffix : Nat := 0
  /-- Whether the code says it's virtual. A trait's methods always are. -/
  virtual : Bool := false
  static : Bool := false
deriving Repr

structure Program where
  classes : List Class
  /-- In the order of their ids. -/
  functions : List Function
  /-- In C++, a method that overrides a virtual one is virtual too, without saying so. -/
  overridingMakesVirtual : Bool := false
deriving Repr

/-! ## Subclasses -/

/-- `Below classes top c`: `c` inherits from `top`, directly or through other classes. -/
inductive Below (classes : List Class) (top : Nat) : Nat → Prop where
  | direct {c : Class} : c ∈ classes → top ∈ c.bases → Below classes top c.id
  | further {c : Class} {middle : Nat} :
      Below classes top middle → c ∈ classes → middle ∈ c.bases → Below classes top c.id

/-- The classes not in `found` that have a base in it. -/
def nextBelow (classes : List Class) (found : List Nat) : List Class :=
  classes.filter fun c => !found.contains c.id && c.bases.any found.contains

/-- `found`, and everything below it. Broken code can have classes that inherit from each
other in a circle, and this still ends. -/
def withBelow (classes : List Class) (found : List Nat) : List Nat :=
  if nextBelow classes found = [] then found
  else withBelow classes (found ++ (nextBelow classes found).map (·.id))
termination_by (classes.filter fun c => !found.contains c.id).length
decreasing_by
  rename_i some_
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ some_
  have hc' := hc
  simp only [nextBelow, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hc
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine Nat.lt_of_lt_of_le (m := List.countP
      (fun d => !found.contains d.id && d.id != c.id) classes + 1) ?_ ?_
  · refine Nat.lt_succ_of_le (List.countP_mono_left ?_)
    intro d _ hd
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_append, not_or, List.mem_map, not_exists, not_and] at hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, bne_iff_ne, ne_eq]
    exact ⟨hd.1, fun same => hd.2 c hc' same.symm⟩
  · have := List.countP_eq_countP_filter_add classes
      (fun d => !found.contains d.id) (fun d => d.id != c.id)
    rw [this, List.countP_filter, List.countP_filter]
    refine Nat.add_le_add (Nat.le_refl _) ?_
    refine List.countP_pos_iff.mpr ⟨c, hc.1, ?_⟩
    simpa using hc.2.1

/-- Every class below `top`. -/
def below (classes : List Class) (top : Nat) : List Nat :=
  (withBelow classes [top]).filter (· != top)

/-! ## Virtual methods -/

/-- Whether a call to `base` runs `f` instead, if `f` is in a subclass. -/
def Function.overrides (f base : Function) : Bool :=
  f.name == base.name && f.params == base.params && f.suffix == base.suffix

/-- Whether `f` is in a class below `top`. -/
def Function.isBelow (p : Program) (f : Function) (top : Nat) : Bool :=
  f.owner.any (below p.classes top).contains

/-- Whether another method may run instead of `f`. -/
def Function.isVirtual (p : Program) (f : Function) : Bool :=
  f.virtual || (p.overridingMakesVirtual && !f.static &&
    p.functions.any fun base =>
      base.virtual && f.overrides base && base.owner.any (f.isBelow p))

/-! ## The decision -/

/-- What the name lookup found for one call. -/
structure Found where
  /-- The functions the name led to. -/
  functions : List Nat
  /-- The classes that the thing it's called on can be. -/
  receivers : List Nat := []
  /-- The code names one exact method, as `Base::run()` does, so no other can run. -/
  exact : Bool := false
  /-- Only the end of a full name matched, not all of it. -/
  byEnding : Bool := false
deriving Repr


/-- Why it's a guess. `FORMAT.md` lists the same codes. -/
inductive Reason where
  /-- It's virtual, so another method may run. -/
  | virtual
  /-- More than one thing has that name. -/
  | several
  /-- Only the end of the full name matched. -/
  | ending
  /-- It's a generic type, and any type that fits may be used. -/
  | generic
deriving DecidableEq, Repr

structure Answer where
  /-- Those the name led to come first, then those that may run instead. -/
  targets : List Nat
  certainty : Certainty
  reason : Option Reason := none
deriving DecidableEq, Repr

/-- The functions the name led to. -/
def named (p : Program) (found : Found) : List Function :=
  p.functions.filter fun f => found.functions.contains f.id

/-- The methods in subclasses that may run instead. -/
def instead (p : Program) (found : Found) : List Function :=
  p.functions.filter fun f =>
    !found.functions.contains f.id &&
    (named p found).any f.overrides &&
    found.receivers.any (f.isBelow p)

def decideCall (p : Program) (found : Found) : Answer :=
  let direct := named p found
  let targets := direct.map (·.id)
  if targets = [] then
    ⟨[], .unknown, none⟩
  else if !found.exact && direct.any (·.isVirtual p) then
    ⟨targets ++ (instead p found).map (·.id), .guessed, some .virtual⟩
  else if 1 < targets.length then
    ⟨targets, .guessed, some .several⟩
  else if found.byEnding then
    ⟨targets, .guessed, some .ending⟩
  else
    ⟨targets, .certain, none⟩

/-! ## Links

A name in a type, or in a list of base classes, leads to classes. Each one gets its own link.
-/

/-- What the name lookup found for one type. -/
structure Reach where
  classes : List Nat := []
  /-- It went through a generic type. -/
  generic : Bool := false
  /-- Only the end of a full name matched, not all of it. -/
  byEnding : Bool := false
deriving DecidableEq, Repr

/-- How sure the links to these classes are. -/
def decideLink (reach : Reach) : Certainty × Option Reason :=
  if reach.classes = [] then (.unknown, none)
  else if reach.generic then (.guessed, some .generic)
  else if 1 < reach.classes.length then (.guessed, some .several)
  else if reach.byEnding then (.guessed, some .ending)
  else (.certain, none)

end Venation
