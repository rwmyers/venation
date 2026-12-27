import Audit
import VenationVerify.Proofs

/-! Fails the build if a proof here rests on more than Lean's three standard axioms. -/

#rests_on_lean_alone VenationVerify
