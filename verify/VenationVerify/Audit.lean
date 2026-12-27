import Lean
import VenationVerify.Proofs

/-!
# What the proofs rest on

Fails the build if a theorem uses anything beyond Lean's three standard axioms. That rules out
`sorry`, `native_decide` and any assumption that Aeneas or a proof here might add.
-/

open Lean Elab Command

syntax (name := restsOnLeanAlone) "#rests_on_lean_alone" (ppSpace ident)+ : command

@[command_elab restsOnLeanAlone]
def checkAxioms : CommandElab := fun stx => do
  for written in stx[1].getArgs do
    let checked ← liftCoreM (realizeGlobalConstNoOverloadWithInfo written)
    let extra := (← collectAxioms checked).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwErrorAt written "{checked} also assumes {extra}"

#rests_on_lean_alone
  Venation.InOrder.nodup
  Venation.check_valid_iff
  Venation.check_brokenLink
  Venation.mem_keepPlaces
  VenationVerify.ids_in_order_spec
  VenationVerify.has_id_spec
  VenationVerify.link_ok_spec
  VenationVerify.first_broken_link_spec
  VenationVerify.check_spec
  VenationVerify.check_accepts_exactly_valid
  VenationVerify.keep_places_spec
