import Lean.Data.Json
import Venation.Graph

/-!
Reads graph files and prints what the model's check says about each: `ok`, or the rule that's
broken and where. The proofs don't cover this. It's here to try the model on real files.
-/

open Lean Venation

def Venation.Rule.code : Rule → String
  | .repeatedId => "repeated_id"
  | .ownerNotAClass => "declared_in_not_a_class"
  | .ownerIsItself => "declared_in_itself"
  | .typeNotAClass => "type_not_a_class"
  | .fileNotListed => "file_not_listed"
  | .sourceWrong => "source_wrong"
  | .targetNotAClass => "target_not_a_class"
  | .viaNotAField => "via_not_a_field"
  | .viaOfAnotherClass => "via_of_another_class"
  | .bodyWithoutFunction => "body_without_function"
  | .callTargetWrong => "call_target_wrong"
  | .certainNotOne => "certain_not_one"
  | .guessedWithoutTarget => "guessed_without_target"
  | .guessedWithoutReason => "guessed_without_reason"
  | .unknownWithTarget => "unknown_with_target"

/-- A name's number is its position in the sorted list of all names. -/
abbrev Numbers := Std.HashMap String Nat

partial def strings (all : Std.HashSet String) : Json → Std.HashSet String
  | .str s => all.insert s
  | .arr a => a.foldl strings all
  | .obj o => o.foldl (fun all key value => strings (all.insert key) value) all
  | _ => all

def field? (j : Json) (key : String) : Option Json :=
  match j.getObjVal? key with
  | .ok .null | .error _ => none
  | .ok value => some value

abbrev Read := ReaderT Numbers (Except String)

def number (j : Json) : Read Nat := do return (← read).getD (← j.getStr?) 0
def list (j : Json) (key : String) : Read (List Json) := do return (← (← j.getObjVal? key).getArr?).toList

def kind (s : String) : Except String Kind :=
  match s with
  | "class" => .ok .class | "field" => .ok .field
  | "method" => .ok .method | "function" => .ok .function
  | _ => .error s!"no such kind: {s}"

def certainty (j : Json) : Except String Certainty := do
  match ← (← j.getObjVal? "certainty").getStr? with
  | "certain" => .ok .certain | "guessed" => .ok .guessed | "unknown" => .ok .unknown
  | s => .error s!"no such certainty: {s}"

def readItem (j : Json) : Read Item := do
  let params ← if (field? j "params").isSome then list j "params" else pure []
  let types := (field? j "type").toList ++ (field? j "returns").toList ++
    params.filterMap (field? · "type")
  return {
    id := ← number (← j.getObjVal? "id")
    kind := ← kind (← (← j.getObjVal? "kind").getStr?)
    owner := ← (field? j "declared_in").mapM number
    types := ← (types.filterMap (field? · "item")).mapM number
    files := ← (← list j "at").mapM fun place => do number (← place.getObjVal? "file") }

def readLink (j : Json) : Read Link := do
  let kind ← match ← (← j.getObjVal? "kind").getStr? with
    | "inherits" => pure .inherits | "implements" => pure .implements | "uses" => pure .uses
    | s => throw s!"no such link: {s}"
  return {
    kind
    source := ← number (← j.getObjVal? "from")
    target := ← (field? j "to").mapM number
    via := ← (field? j "via").mapM number
    certainty := ← certainty j
    reason := (field? j "why").isSome }

/-- Every call in some steps, however deep, in file order. -/
partial def calls (steps : Json) : Read (List Call) := do
  let mut found := []
  for step in ← steps.getArr? do
    let kind ← (← step.getObjVal? "step").getStr?
    if kind == "call" then
      found := found ++ [{
        targets := ← (← list step "to").mapM number
        certainty := ← certainty step
        reason := (field? step "why").isSome }]
    let inner := match kind with
      | "if" => ["then", "else"]
      | "loop" | "closure" | "try" => ["body"]
      | _ => []
    for key in inner do
      if let some steps := field? step key then found := found ++ (← calls steps)
    let branches := match kind with
      | "switch" => ["cases"]
      | "try" => ["handlers"]
      | _ => []
    for key in branches do
      for branch in ← list step key do
        found := found ++ (← calls (← branch.getObjVal? "body"))
  return found

def readGraph (j : Json) : Read Graph := do
  let items ← (← list j "items").mapM readItem
  let bodies ← (← (← j.getObjVal? "bodies").getObj?).toList.mapM fun (id, steps) => do
    return { owner := ← number id, calls := ← calls steps }
  return {
    files := ← (← list j "files").mapM fun file => do number (← file.getObjVal? "path")
    items := items.mergeSort fun a b => a.id ≤ b.id
    links := ← (← list j "links").mapM readLink
    bodies }

def spot : Spot → String
  | .item i => s!"item {i}" | .link i => s!"link {i}"
  | .body i => s!"body {i}" | .call b i => s!"body {b} call {i}"

def main (files : List String) : IO UInt32 := do
  let mut failed := false
  for file in files do
    let text ← IO.FS.readFile file
    let result : Except String Graph := do
      let j ← Json.parse text
      let names := (strings ∅ j).toArray.qsort (· < ·)
      let numbers : Numbers := names.size.fold (init := ∅) fun i _ map => map.insert names[i]! i
      (readGraph j).run numbers
    match result with
    | .error why => failed := true; IO.println s!"{file}: can't be read: {why}"
    | .ok g =>
      match check g with
      | none => IO.println s!"{file}: ok"
      | some p => IO.println s!"{file}: {p.rule.code} at {spot p.spot}"
  return if failed then 1 else 0
