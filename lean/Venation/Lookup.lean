import Venation.Calls

/-!
# Following a name to a class

The Rust isn't proven to follow this. Both get the same random inputs and have to agree.

A full name is a list of parts: `app::Heater` is `[app, Heater]`, with a number for each part.
If a table of classes or aliases has a name twice, the first one counts.
-/

namespace Venation

abbrev Name := List Nat

/-- A type, as far as it helps to find a class. -/
inductive Ty where
  /-- The class the code is in. -/
  | self
  /-- A pointer or reference to another type. -/
  | through (to : Ty)
  /-- A generic type or a union, and the types it can be. -/
  | generic (bounds : List Ty)
  /-- A name in the code. It can stand for any of the candidates, and the first one that
  exists wins. If none does, `ending` accepts a full name that ends this way. -/
  | named (candidates : List Name) (ending : Option Name)
  /-- Nothing that leads to a class. -/
  | other

/-- Everything one language's files say about names. -/
structure Names where
  /-- Each full name's classes. Two files can use the same one. -/
  classes : List (Name × List Nat)
  /-- `using Handler = std::function<...>` -/
  typeAliases : List (Name × Ty)
  /-- `use other::name`: a name, and what it can stand for. -/
  nameAliases : List (Name × List Name)
  /-- `use other::*`: a scope, and what it can also look in. -/
  globs : List (Name × List Name)
  /-- The file each class is in. -/
  fileOf : Nat → Nat

/-! ## From one name to another -/

/-- A search that remembers the names it has tried. -/
abbrev Search (α : Type) := List Name → Option α × List Name

/-- The first name that leads somewhere. -/
def tryEach (follow : Name → Search α) : List Name → Search α
  | [], seen => (none, seen)
  | name :: rest, seen =>
    match follow name seen with
    | (some found, seen) => (some found, seen)
    | (none, seen) => tryEach follow rest seen

/-- Replaces the start of a name, trying the longest start first. An alias for that start
settles it. A glob doesn't: if it leads nowhere, shorter starts are tried. -/
def tryStarts (names : Names) (follow : Name → Search α) (full : Name) : Nat → Search α
  | 0, seen => (none, seen)
  | n + 1, seen =>
    let start := full.take (n + 1)
    let rest := full.drop (n + 1)
    match names.nameAliases.lookup start with
    | some candidates => tryEach follow (candidates.map (· ++ rest)) seen
    | none =>
      let scopes := if rest = [] then [] else
        (names.globs.filter (·.1 == start)).flatMap (·.2)
      match tryEach follow (scopes.map (· ++ rest)) seen with
      | (some found, seen) => (some found, seen)
      | (none, seen) => tryStarts names follow full n seen

/-- An alias can make a name longer each time it's followed, so a search stops for good
after this many names. -/
def mostNames : Nat := 61

/-- Looks a full name up, going through aliases and globs. Each step tries a new name, so
`steps` never runs out before `mostNames` does. -/
def follow (names : Names) (lookup : Name → Option α) : (steps : Nat) → Name → Search α
  | 0, _, seen => (none, seen)
  | steps + 1, full, seen =>
    if seen.contains full || mostNames ≤ seen.length then (none, seen)
    else
      let seen := full :: seen
      match lookup full with
      | some found => (some found, seen)
      | none => tryStarts names (follow names lookup steps) full full.length seen

/-- The first candidate that leads somewhere. Each one starts a new search. -/
def find (names : Names) (lookup : Name → Option α) (candidates : List Name) : Option α :=
  candidates.findSome? fun name => (follow names lookup (mostNames + 1) name []).1

/-! ## From a type to its classes -/

/-- What a name can lead to. An alias comes with its own name. -/
inductive Meaning where
  | classes (ids : List Nat)
  | alias (name : Name) (type : Ty)

def Names.classesOf (names : Names) (full : Name) : List Nat :=
  (names.classes.lookup full).getD []

def Names.meaning (names : Names) (full : Name) : Option Meaning :=
  match names.classesOf full with
  | [] => (names.typeAliases.lookup full).map (.alias full)
  | ids => some (.classes ids)

/-- What the longer full names that end this way lead to. -/
def Names.endingIn (names : Names) (ending : Name) : Option Meaning :=
  let every := names.classes.map (·.1) ++ names.typeAliases.map (·.1)
  match every.filter fun full => ending.isSuffixOf full && ending.length < full.length with
  | [] => none
  | [full] =>
    match names.typeAliases.lookup full with
    | some type => some (.alias full type)
    | none => some (.classes (names.classesOf full))
  | several => some (.classes (several.flatMap names.classesOf).eraseDups)

/-- If some of the classes are in the file the code is in, it means those. -/
def Names.preferHere (names : Names) (file : Nat) (ids : List Nat) : List Nat :=
  match ids.filter (names.fileOf · == file) with
  | [] => ids
  | here => here

/-- The classes a type leads to, and the aliases it went through. An alias can lead back to
itself, so each is followed once. That still finds every class, because the first time adds
all that it leads to. -/
def reachIn (names : Names) (me : Option Nat) (file : Nat) :
    (steps : Nat) → Ty → List Name → Reach × List Name
  | 0, _, followed => ({}, followed)
  | steps + 1, type, followed =>
    match type with
    | .other => ({}, followed)
    | .self => ({ classes := me.toList }, followed)
    | .through to => reachIn names me file steps to followed
    | .generic bounds =>
      bounds.foldl (init := ({ generic := true }, followed)) fun (all, followed) bound =>
        let (one, followed) := reachIn names me file steps bound followed
        ({ classes := (all.classes ++ one.classes).eraseDups
           generic := true
           byEnding := all.byEnding || one.byEnding }, followed)
    | .named candidates ending =>
      let (meaning, byEnding) := match find names names.meaning candidates with
        | some meaning => (some meaning, false)
        | none => (ending.bind names.endingIn, true)
      match meaning with
      | none => ({}, followed)
      | some (.classes []) => ({}, followed)
      | some (.classes ids) => ({ classes := names.preferHere file ids, byEnding }, followed)
      | some (.alias name type) =>
        if followed.contains name then ({}, followed)
        else reachIn names me file steps type (name :: followed)

/-- How many types are inside each other. -/
def Ty.depth : Ty → Nat
  | .through to => to.depth + 1
  | .generic bounds => (bounds.attach.map fun ⟨bound, _⟩ => bound.depth).foldl max 0 + 1
  | _ => 1

/-- `me` is the class the code is in, and `file` its file. -/
def reach (names : Names) (me : Option Nat) (file : Nat) (type : Ty) : Reach :=
  -- Enough to go through every alias once and reach the innermost type each time
  let steps := (names.typeAliases.map (·.2.depth)).foldl (· + ·) type.depth + 1
  (reachIn names me file steps type []).1

/-! ## From a class to its methods -/

/-- The methods with a name on these classes, or else on the nearest bases that have one.
`isTrait` says whether a method came from a trait. The class's own go before those. -/
def methodsNamed (p : Program) (isTrait : Nat → Bool) (name : Nat) :
    (steps : Nat) → (level seen : List Nat) → List Nat
  | 0, _, _ => []
  | steps + 1, level, seen =>
    let here := level.flatMap fun c =>
      (p.functions.filter fun f => f.owner == some c && f.name == name).map (·.id)
    if here ≠ [] then
      match here.filter (!isTrait ·) with
      | [] => here
      | own => own
    else
      let up := level.flatMap fun c =>
        (p.classes.filter (·.id == c)).flatMap (·.bases)
      match (up.filter fun c => !seen.contains c).eraseDups with
      | [] => []
      | next => methodsNamed p isTrait name steps next (seen ++ next)

end Venation
