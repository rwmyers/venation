/-!
# Which graphs are valid

The rules of `FORMAT.md` that need the whole file. The schema checks the shape of each entry.

Names are numbers here. Before the check runs, every id and every file path in the file is
replaced by its position in one sorted list of names, so two numbers are equal exactly when
the names are.
-/

namespace Venation

inductive Kind where
  | class | field | method | function
deriving DecidableEq, Repr

inductive Certainty where
  | certain | guessed | unknown
deriving DecidableEq, Repr

structure Item where
  id : Nat
  kind : Kind
  /-- The class it's declared in. -/
  owner : Option Nat := none
  /-- The project types that its own type, its parameters and its result name. -/
  types : List Nat := []
  /-- The file of each place it appears. -/
  files : List Nat := []
deriving Repr

inductive LinkKind where
  | inherits | implements | uses
deriving DecidableEq, Repr

structure Link where
  kind : LinkKind
  source : Nat
  /-- Nothing for a type outside the project, which the file names as plain text. -/
  target : Option Nat
  /-- The field that makes a class use another. -/
  via : Option Nat := none
  certainty : Certainty
  /-- Whether the file gives a reason. -/
  reason : Bool := false
deriving Repr

structure Call where
  targets : List Nat
  certainty : Certainty
  reason : Bool := false
deriving Repr

/-- The calls in one function or method, in order. Branches and loops don't matter here. -/
structure Body where
  owner : Nat
  calls : List Call
deriving Repr

structure Graph where
  /-- The listed files. -/
  files : List Nat
  /-- In the order of their ids. -/
  items : List Item
  links : List Link
  bodies : List Body
deriving Repr

/-! ## The rules -/

/-- `id` is an item of one of these kinds. -/
def Graph.Has (g : Graph) (kinds : List Kind) (id : Nat) : Prop :=
  ∃ item ∈ g.items, item.id = id ∧ item.kind ∈ kinds

/-- `field` is a field that's declared in `owner`. -/
def Graph.HasField (g : Graph) (owner field : Nat) : Prop :=
  ∃ item ∈ g.items, item.id = field ∧ item.kind = .field ∧ item.owner = some owner

/-- Certain has exactly one target. Guessed has at least one, and a reason. Unknown has none. -/
def CertaintyOk (certainty : Certainty) (targets : Nat) (reason : Bool) : Prop :=
  match certainty with
  | .certain => targets = 1
  | .guessed => 1 ≤ targets ∧ reason = true
  | .unknown => targets = 0

/-- What can be at the start of a link. Only `uses` can start at a function. -/
def LinkKind.sources : LinkKind → List Kind
  | .inherits | .implements => [.class]
  | .uses => [.class, .function]

def callable : List Kind := [.method, .function]

structure ItemOk (g : Graph) (item : Item) : Prop where
  owner : ∀ id ∈ item.owner, g.Has [.class] id
  /-- Nothing is declared inside itself. A field can still have its own class as its type. -/
  notInItself : item.owner ≠ some item.id
  types : ∀ id ∈ item.types, g.Has [.class] id
  files : ∀ file ∈ item.files, file ∈ g.files

structure LinkOk (g : Graph) (link : Link) : Prop where
  source : g.Has link.kind.sources link.source
  target : ∀ id ∈ link.target, g.Has [.class] id
  via : ∀ id ∈ link.via, g.Has [.field] id
  /-- The field belongs to the class that the link starts at. -/
  viaOwn : ∀ id ∈ link.via, g.HasField link.source id
  certainty : CertaintyOk link.certainty link.target.toList.length link.reason

structure CallOk (g : Graph) (call : Call) : Prop where
  targets : ∀ id ∈ call.targets, g.Has callable id
  certainty : CertaintyOk call.certainty call.targets.length call.reason

structure BodyOk (g : Graph) (body : Body) : Prop where
  owner : g.Has callable body.owner
  calls : ∀ call ∈ body.calls, CallOk g call

/-- Every id is greater than all the ones before it, so none is there twice. -/
def InOrder (ids : List Nat) : Prop := ids.Pairwise (· < ·)

structure Valid (g : Graph) : Prop where
  ids : InOrder (g.items.map (·.id))
  items : ∀ item ∈ g.items, ItemOk g item
  links : ∀ link ∈ g.links, LinkOk g link
  bodies : ∀ body ∈ g.bodies, BodyOk g body

/-! ## The check

It gives the first problem it finds. It looks at the ids, then items, links and bodies.
-/

/-- What's wrong. `FORMAT.md` lists the same names. -/
inductive Rule where
  | repeatedId
  | ownerNotAClass | ownerIsItself | typeNotAClass | fileNotListed
  | sourceWrong | targetNotAClass | viaNotAField | viaOfAnotherClass
  | bodyWithoutFunction | callTargetWrong
  | certainNotOne | guessedWithoutTarget | guessedWithoutReason | unknownWithTarget
deriving DecidableEq, Repr

/-- Where it is, counting from 0 in the lists above. -/
inductive Spot where
  | item (i : Nat)
  | link (i : Nat)
  | body (i : Nat)
  | call (body i : Nat)
deriving DecidableEq, Repr

structure Problem where
  rule : Rule
  spot : Spot
deriving DecidableEq, Repr

def Graph.has (g : Graph) (kinds : List Kind) (id : Nat) : Bool :=
  g.items.any fun item => item.id == id && kinds.contains item.kind

def Graph.hasField (g : Graph) (owner field : Nat) : Bool :=
  g.items.any fun item => item.id == field && item.kind == .field && item.owner == some owner

/-- The rule that's broken, if `ok` is false. -/
def need (ok : Bool) (rule : Rule) : Option Rule := if ok then none else some rule

def certaintyProblem (certainty : Certainty) (targets : Nat) (reason : Bool) : Option Rule :=
  match certainty with
  | .certain => need (targets == 1) .certainNotOne
  | .guessed => (need (targets != 0) .guessedWithoutTarget).or (need reason .guessedWithoutReason)
  | .unknown => need (targets == 0) .unknownWithTarget

def itemProblem (g : Graph) (item : Item) : Option Rule :=
  (need (item.owner.all (g.has [.class])) .ownerNotAClass).or <|
  (need (item.owner != some item.id) .ownerIsItself).or <|
  (need (item.types.all (g.has [.class])) .typeNotAClass).or <|
  need (item.files.all g.files.contains) .fileNotListed

def linkProblem (g : Graph) (link : Link) : Option Rule :=
  (need (g.has link.kind.sources link.source) .sourceWrong).or <|
  (need (link.target.all (g.has [.class])) .targetNotAClass).or <|
  (need (link.via.all (g.has [.field])) .viaNotAField).or <|
  (need (link.via.all (g.hasField link.source)) .viaOfAnotherClass).or <|
  certaintyProblem link.certainty link.target.toList.length link.reason

def callProblem (g : Graph) (call : Call) : Option Rule :=
  (need (call.targets.all (g.has callable)) .callTargetWrong).or <|
  certaintyProblem call.certainty call.targets.length call.reason

/-- The first entry of a list with a problem, and where it is. -/
def firstProblem (find : α → Option Rule) (spot : Nat → Spot) : List α → Option Problem :=
  go 0
where
  go (i : Nat) : List α → Option Problem
    | [] => none
    | entry :: rest =>
      match find entry with
      | some rule => some ⟨rule, spot i⟩
      | none => go (i + 1) rest

/-- The first item whose id isn't greater than the one before it. The items come sorted by
id, so that only happens if an id is there twice. -/
def orderProblem (ids : List Nat) : Option Problem :=
  go 1 ids
where
  go (i : Nat) : List Nat → Option Problem
    | a :: b :: rest => if a < b then go (i + 1) (b :: rest) else some ⟨.repeatedId, .item i⟩
    | _ => none

/-- A body's own problem comes first, then those of its calls. -/
def bodiesProblem (g : Graph) (bodies : List Body) : Option Problem :=
  go 0 bodies
where
  go (i : Nat) : List Body → Option Problem
    | [] => none
    | body :: rest =>
      if g.has callable body.owner then
        (firstProblem (callProblem g) (.call i) body.calls).or (go (i + 1) rest)
      else some ⟨.bodyWithoutFunction, .body i⟩

def check (g : Graph) : Option Problem :=
  (orderProblem (g.items.map (·.id))).or <|
  (firstProblem (itemProblem g) .item g.items).or <|
  (firstProblem (linkProblem g) .link g.links).or <|
  bodiesProblem g g.bodies

/-! ## What each answer means

`Theorems.lean` uses this to say that the check never names a problem that isn't there.
-/

def certaintyBreaks (certainty : Certainty) (targets : Nat) (reason : Bool) : Rule → Prop
  | .certainNotOne => certainty = .certain ∧ targets ≠ 1
  | .guessedWithoutTarget => certainty = .guessed ∧ targets = 0
  | .guessedWithoutReason => certainty = .guessed ∧ reason = false
  | .unknownWithTarget => certainty = .unknown ∧ targets ≠ 0
  | _ => False

def itemBreaks (g : Graph) (item : Item) : Rule → Prop
  | .ownerNotAClass => ∃ id ∈ item.owner, ¬ g.Has [.class] id
  | .ownerIsItself => item.owner = some item.id
  | .typeNotAClass => ∃ id ∈ item.types, ¬ g.Has [.class] id
  | .fileNotListed => ∃ file ∈ item.files, file ∉ g.files
  | _ => False

def linkBreaks (g : Graph) (link : Link) : Rule → Prop
  | .sourceWrong => ¬ g.Has link.kind.sources link.source
  | .targetNotAClass => ∃ id ∈ link.target, ¬ g.Has [.class] id
  | .viaNotAField => ∃ id ∈ link.via, ¬ g.Has [.field] id
  | .viaOfAnotherClass => ∃ id ∈ link.via, ¬ g.HasField link.source id
  | rule => certaintyBreaks link.certainty link.target.toList.length link.reason rule

def callBreaks (g : Graph) (call : Call) : Rule → Prop
  | .callTargetWrong => ∃ id ∈ call.targets, ¬ g.Has callable id
  | rule => certaintyBreaks call.certainty call.targets.length call.reason rule

/-- The entry at that spot breaks that rule. -/
def Problem.IsReal (g : Graph) : Problem → Prop
  | ⟨.repeatedId, .item i⟩ =>
    ∃ before item, 0 < i ∧ g.items[i - 1]? = some before ∧ g.items[i]? = some item ∧
      item.id ≤ before.id
  | ⟨rule, .item i⟩ => ∃ item, g.items[i]? = some item ∧ itemBreaks g item rule
  | ⟨rule, .link i⟩ => ∃ link, g.links[i]? = some link ∧ linkBreaks g link rule
  | ⟨rule, .body i⟩ =>
    ∃ body, g.bodies[i]? = some body ∧ rule = .bodyWithoutFunction ∧ ¬ g.Has callable body.owner
  | ⟨rule, .call b i⟩ =>
    ∃ body call, g.bodies[b]? = some body ∧ body.calls[i]? = some call ∧ callBreaks g call rule

end Venation
