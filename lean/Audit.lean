import Lean
import Venation

/-!
# What the proofs rest on

`#rests_on_lean_alone Name` fails the build if any theorem in that namespace uses more than
Lean's three standard axioms. That rules out `sorry`, `native_decide` and any assumption that
was added along the way.
-/

open Lean Elab Command

syntax (name := restsOnLeanAlone) "#rests_on_lean_alone " ident : command

@[command_elab restsOnLeanAlone]
def checkAxioms : CommandElab := fun stx => do
  let space := stx[1].getId
  let theorems := (← getEnv).constants.fold (init := #[]) fun all constant info =>
    if space.isPrefixOf constant && info matches .thmInfo _ then all.push constant else all
  if theorems.isEmpty then throwErrorAt stx[1] "there are no theorems in {space}"
  for checked in theorems do
    let extra := (← collectAxioms checked).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwErrorAt stx[1] "{checked} also assumes {extra}"

#rests_on_lean_alone Venation
