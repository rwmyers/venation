import Lean.Data.Json
import Venation.Lookup

/-!
Asks the model the questions that tools/record-canopy.py recorded, and compares the answers with
canopy's. The proofs don't cover this. It's here to show that the model describes canopy.
-/

open Lean Venation

abbrev Read := Except String

def get (j : Json) (key : String) : Read Json := j.getObjVal? key
def list (j : Json) : Read (List Json) := return (← j.getArr?).toList
def nat (j : Json) : Read Nat := j.getNat?
def nats (j : Json) : Read (List Nat) := do (← list j).mapM nat
def orNull (j : Json) (read : Json → Read α) : Read (Option α) :=
  if j.isNull then return none else some <$> read j

partial def readTy (j : Json) : Read Ty := do
  if let .ok _ := get j "self" then return .self
  if let .ok bounds := get j "generic" then return .generic (← (← list bounds).mapM readTy)
  if let .ok to := get j "through" then return .through (← readTy to)
  if let .ok candidates := get j "named" then
    return .named (← (← list candidates).mapM nats) (← orNull (← get j "ending") nats)
  return .other

/-- `[[name, value], ...]` -/
def table (j : Json) (read : Json → Read α) : Read (List (Venation.Name × α)) := do
  (← list j).mapM fun row => do return (← nats (← row.getArrVal? 0), ← read (← row.getArrVal? 1))

def readCertainty (j : Json) : Read Certainty := do
  match ← j.getStr? with
  | "certain" => return .certain | "guessed" => return .guessed | "unknown" => return .unknown
  | s => throw s!"no such certainty: {s}"

def readReason (j : Json) : Read Reason := do
  match ← j.getStr? with
  | "virtual" => return .virtual | "several" => return .several
  | "ending" => return .ending | "generic" => return .generic
  | s => throw s!"no such reason: {s}"

structure Score where
  same : Nat := 0
  different : List String := []

def Score.add (score : Score) (same : Bool) (question : Json) : Score :=
  if same then { score with same := score.same + 1 }
  else { score with different := question.compress :: score.different }

/-- The scores for calls, types and methods. -/
def replay (j : Json) : Read (Score × Score × Score) := do
  let classRows ← list (← get j "classes")
  let functionRows ← list (← get j "functions")
  let classes ← classRows.zipIdx.mapM fun (row, id) => do
    return { id, bases := ← nats (← get row "bases") : Class }
  let functions ← functionRows.zipIdx.mapM fun (row, id) => do
    return {
      id
      owner := ← orNull (← get row "owner") nat
      name := ← nat (← get row "name")
      params := ← nat (← get row "params")
      suffix := ← nat (← get row "suffix")
      virtual := ← (← get row "virtual").getBool?
      static := ← (← get row "static").getBool? : Function }
  let program : Program := {
    classes, functions
    overridingMakesVirtual := ← (← get j "overriding_makes_virtual").getBool? }
  let files := (← classRows.mapM fun row => do nat (← get row "file")).toArray
  let traits := (← functionRows.mapM fun row => do (← get row "trait").getBool?).toArray
  let tables ← get j "names"
  let names : Names := {
    classes := ← table (← get tables "classes") nats
    typeAliases := ← table (← get tables "type_aliases") readTy
    nameAliases := ← table (← get tables "name_aliases") fun row => do (← list row).mapM nats
    globs := ← table (← get tables "globs") fun row => do (← list row).mapM nats
    fileOf := (files[·]!) }

  let mut calls : Score := {}
  for question in ← list (← get j "calls") do
    let answer ← get question "answer"
    let expected : Answer := {
      targets := ← nats (← answer.getArrVal? 0)
      certainty := ← readCertainty (← answer.getArrVal? 1)
      reason := ← orNull (← answer.getArrVal? 2) readReason }
    let got := decideCall program {
      functions := ← nats (← get question "functions")
      receivers := ← nats (← get question "receivers")
      exact := ← (← get question "exact").getBool?
      byEnding := ← (← get question "by_ending").getBool? }
    calls := calls.add (got = expected) question

  let mut reaches : Score := {}
  for question in ← list (← get j "reaches") do
    let answer ← get question "answer"
    let expected : Reach := {
      classes := ← nats (← answer.getArrVal? 0)
      generic := ← (← answer.getArrVal? 1).getBool?
      byEnding := ← (← answer.getArrVal? 2).getBool? }
    let got := reach names (← orNull (← get question "me") nat) (← nat (← get question "file"))
      (← readTy (← get question "type"))
    reaches := reaches.add (got = expected) question

  let mut methods : Score := {}
  for question in ← list (← get j "methods") do
    let start ← nat (← get question "class")
    let got := methodsNamed program (traits[·]!) (← nat (← get question "name"))
      (classes.length + 1) [start] [start]
    methods := methods.add (got.mergeSort (· ≤ ·) = (← nats (← get question "answer"))) question
  return (calls, reaches, methods)

def main (files : List String) : IO UInt32 := do
  let mut failed := false
  for file in files do
    let text ← IO.FS.readFile file
    -- The scores for each language, added up
    let mut scores : List (String × Score) := []
    for language in ← IO.ofExcept (Json.parse text >>= list) do
      let (calls, types, methods) ← IO.ofExcept (replay language)
      let name ← IO.ofExcept (do (← get language "language").getStr?)
      for (what, score) in [("calls", calls), ("types", types), ("methods", methods)] do
        let key := s!"{name} {what}"
        let before := (scores.lookup key).getD {}
        let both := { same := before.same + score.same, different := before.different ++ score.different }
        scores := if (scores.lookup key).isSome
          then scores.map fun (k, s) => if k == key then (k, both) else (k, s)
          else scores ++ [(key, both)]
        if !score.different.isEmpty then
          if !failed then IO.println s!"the first one: {(language.setObjVal! "reaches" .null).compress}"
          failed := true
    for (key, score) in scores.filter fun (_, s) => s.same + s.different.length != 0 do
      IO.println s!"{file} {key}: {score.same} the same, {score.different.length} different"
      for question in score.different.take 3 do IO.println s!"  {question}"
  return if failed then 1 else 0
