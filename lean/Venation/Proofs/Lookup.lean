import Venation.Lookup

namespace Venation

variable {names : Names} {lookup : Name → Option α}

/-- What `follow` may answer: something the table holds. -/
def Real (lookup : Name → Option α) (search : Name → Search α) : Prop :=
  ∀ name seen x, (search name seen).1 = some x → ∃ full, lookup full = some x

theorem tryEach_real {search : Name → Search α} (real : Real lookup search) :
    ∀ {list : List Name} {seen : List Name} {x : α},
      (tryEach search list seen).1 = some x → ∃ full, lookup full = some x
  | [], _, _, h => by simp [tryEach] at h
  | name :: rest, seen, x, h => by
    unfold tryEach at h
    split at h
    · rename_i y _ hit
      exact real name seen x (by rw [hit]; exact h)
    · exact tryEach_real real h

theorem tryStarts_real {search : Name → Search α} (real : Real lookup search) {full : Name} :
    ∀ {n : Nat} {seen : List Name} {x : α},
      (tryStarts names search full n seen).1 = some x → ∃ name, lookup name = some x
  | 0, _, _, h => by simp [tryStarts] at h
  | n + 1, seen, x, h => by
    unfold tryStarts at h
    simp only at h
    split at h
    · exact tryEach_real real h
    · split at h
      · rename_i y _ hit
        exact tryEach_real real (by rw [hit]; exact h)
      · exact tryStarts_real real h

theorem follow_real : ∀ steps, Real lookup (follow names lookup steps)
  | 0, _, _, _, h => by simp [follow] at h
  | steps + 1, name, seen, x, h => by
    unfold follow at h
    split at h
    · simp at h
    · simp only at h
      split at h
      · rename_i y hit
        exact ⟨name, by rw [hit]; exact h⟩
      · exact tryStarts_real (follow_real steps) h

theorem find_real {candidates : List Name} {x : α} (h : find names lookup candidates = some x) :
    ∃ full, lookup full = some x := by
  obtain ⟨name, _, hit⟩ := List.exists_of_findSome?_eq_some h
  exact follow_real _ _ _ _ hit

theorem find_first {name : Name} {rest : List Name} {x : α} (h : lookup name = some x) :
    find names lookup (name :: rest) = some x := by
  have hit : (follow names lookup (mostNames + 1) name []).1 = some x := by
    unfold follow; simp [h, mostNames]
  unfold Venation.find
  rw [List.findSome?_cons, hit]

theorem methodsNamed_named {p : Program} {isTrait : Nat → Bool} {name : Nat} :
    ∀ {steps : Nat} {level seen : List Nat} {id : Nat},
      id ∈ methodsNamed p isTrait name steps level seen →
        ∃ f ∈ p.functions, f.id = id ∧ f.name = name
  | 0, _, _, _, h => by simp [methodsNamed] at h
  | steps + 1, level, seen, id, h => by
    unfold methodsNamed at h
    simp only at h
    split at h
    · have here : id ∈ level.flatMap fun c =>
          (p.functions.filter fun f => f.owner == some c && f.name == name).map (·.id) := by
        split at h
        · exact h
        · exact (List.mem_filter.mp h).1
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp here
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hf
      exact ⟨f, hf.1, rfl, hf.2.2⟩
    · split at h
      · simp at h
      · exact methodsNamed_named h

end Venation
