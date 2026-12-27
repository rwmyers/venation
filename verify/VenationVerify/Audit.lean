import Audit
import VenationVerify.Graph
import VenationVerify.Calls
import VenationVerify.Views

/-! Fails the build if a proof here rests on more than Lean's three standard axioms. -/

#rests_on_lean_alone VenationVerify
