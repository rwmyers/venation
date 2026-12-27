import Venation.Graph

namespace Venation

theorem has_iff {g : Graph} {kinds : List Kind} {id : Nat} :
    g.has kinds id = true ↔ g.Has kinds id := by
  simp [Graph.has, Graph.Has, List.any_eq_true]

theorem need_none {ok : Bool} {rule : Rule} : need ok rule = none ↔ ok = true := by
  cases ok <;> simp [need]

theorem need_some {ok : Bool} {rule r : Rule} :
    need ok rule = some r ↔ ok = false ∧ rule = r := by
  cases ok <;> simp [need]

theorem all_has {g : Graph} {kinds : List Kind} {ids : List Nat} :
    ids.all (g.has kinds) = true ↔ ∀ id ∈ ids, g.Has kinds id := by
  simp [List.all_eq_true, has_iff]

theorem option_all_has {g : Graph} {kinds : List Kind} {id : Option Nat} :
    id.all (g.has kinds) = true ↔ ∀ i ∈ id, g.Has kinds i := by
  cases id <;> simp [has_iff]

theorem not_all_has {g : Graph} {kinds : List Kind} {ids : List Nat} :
    ids.all (g.has kinds) = false ↔ ∃ id ∈ ids, ¬ g.Has kinds id := by
  simp [← has_iff]

theorem not_option_all_has {g : Graph} {kinds : List Kind} {id : Option Nat} :
    id.all (g.has kinds) = false ↔ ∃ i ∈ id, ¬ g.Has kinds i := by
  cases id <;> simp [← has_iff]

theorem hasField_iff {g : Graph} {owner field : Nat} :
    g.hasField owner field = true ↔ g.HasField owner field := by
  simp [Graph.hasField, Graph.HasField, List.any_eq_true, and_assoc]

theorem option_all_hasField {g : Graph} {owner : Nat} {id : Option Nat} :
    id.all (g.hasField owner) = true ↔ ∀ i ∈ id, g.HasField owner i := by
  cases id <;> simp [hasField_iff]

theorem not_option_all_hasField {g : Graph} {owner : Nat} {id : Option Nat} :
    id.all (g.hasField owner) = false ↔ ∃ i ∈ id, ¬ g.HasField owner i := by
  cases id <;> simp [← hasField_iff]

/-! ## One entry -/

theorem certaintyProblem_none {c : Certainty} {n : Nat} {reason : Bool} :
    certaintyProblem c n reason = none ↔ CertaintyOk c n reason := by
  cases c <;> simp [certaintyProblem, CertaintyOk, need_none, Option.or_eq_none_iff,
    Nat.one_le_iff_ne_zero]

theorem certaintyProblem_some {c : Certainty} {n : Nat} {reason : Bool} {rule : Rule}
    (h : certaintyProblem c n reason = some rule) : certaintyBreaks c n reason rule := by
  cases c <;> simp only [certaintyProblem, Option.or_eq_some_iff, need_some, need_none] at h
  · obtain ⟨h, rfl⟩ := h; simpa [certaintyBreaks] using h
  · rcases h with ⟨h, rfl⟩ | ⟨_, h, rfl⟩ <;> simpa [certaintyBreaks] using h
  · obtain ⟨h, rfl⟩ := h; simpa [certaintyBreaks] using h

theorem itemProblem_none {g : Graph} {item : Item} :
    itemProblem g item = none ↔ ItemOk g item := by
  simp only [itemProblem, Option.or_eq_none_iff, need_none, option_all_has, all_has]
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, by simpa using b, c, by simpa using d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, by simpa using b, c, by simpa using d⟩

theorem itemProblem_some {g : Graph} {item : Item} {rule : Rule}
    (h : itemProblem g item = some rule) : itemBreaks g item rule := by
  simp only [itemProblem, Option.or_eq_some_iff, need_some, not_option_all_has,
    not_all_has] at h
  rcases h with ⟨h, rfl⟩ | ⟨_, ⟨h, rfl⟩ | ⟨_, ⟨h, rfl⟩ | ⟨_, h, rfl⟩⟩⟩
  · exact h
  · simpa [itemBreaks] using h
  · exact h
  · simpa [itemBreaks] using h

theorem linkProblem_none {g : Graph} {link : Link} :
    linkProblem g link = none ↔ LinkOk g link := by
  simp only [linkProblem, Option.or_eq_none_iff, need_none, option_all_has, has_iff,
    option_all_hasField, certaintyProblem_none]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- A rule about certainty isn't one of the others. -/
theorem certaintyBreaks_link {g : Graph} {link : Link} {rule : Rule}
    (h : certaintyBreaks link.certainty link.target.toList.length link.reason rule) :
    linkBreaks g link rule := by
  cases rule <;> first | exact h | exact h.elim

theorem certaintyBreaks_call {g : Graph} {call : Call} {rule : Rule}
    (h : certaintyBreaks call.certainty call.targets.length call.reason rule) :
    callBreaks g call rule := by
  cases rule <;> first | exact h | exact h.elim

theorem linkProblem_some {g : Graph} {link : Link} {rule : Rule}
    (h : linkProblem g link = some rule) : linkBreaks g link rule := by
  simp only [linkProblem, Option.or_eq_some_iff, need_some, not_option_all_has,
    not_option_all_hasField] at h
  rcases h with ⟨h, rfl⟩ | ⟨_, ⟨h, rfl⟩ | ⟨_, ⟨h, rfl⟩ | ⟨_, ⟨h, rfl⟩ | ⟨_, h⟩⟩⟩⟩
  · simpa [linkBreaks, ← has_iff] using h
  · exact h
  · exact h
  · exact h
  · exact certaintyBreaks_link (certaintyProblem_some h)

theorem callProblem_none {g : Graph} {call : Call} :
    callProblem g call = none ↔ CallOk g call := by
  simp only [callProblem, Option.or_eq_none_iff, need_none, all_has, certaintyProblem_none]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem callProblem_some {g : Graph} {call : Call} {rule : Rule}
    (h : callProblem g call = some rule) : callBreaks g call rule := by
  simp only [callProblem, Option.or_eq_some_iff, need_some, not_all_has] at h
  rcases h with ⟨h, rfl⟩ | ⟨_, h⟩
  · exact h
  · exact certaintyBreaks_call (certaintyProblem_some h)

/-! ## A list of entries -/

theorem firstProblem_go_none {find : α → Option Rule} {spot : Nat → Spot} {l : List α} :
    ∀ {i : Nat}, firstProblem.go find spot i l = none ↔ ∀ a ∈ l, find a = none := by
  induction l with
  | nil => simp [firstProblem.go]
  | cons a l ih =>
    intro i
    simp only [firstProblem.go]
    cases h : find a <;> simp [h, ih]

theorem firstProblem_none {find : α → Option Rule} {spot : Nat → Spot} {l : List α} :
    firstProblem find spot l = none ↔ ∀ a ∈ l, find a = none := firstProblem_go_none

theorem firstProblem_go_some {find : α → Option Rule} {spot : Nat → Spot} {l : List α}
    {p : Problem} : ∀ {i : Nat}, firstProblem.go find spot i l = some p →
      ∃ j a, l[j]? = some a ∧ find a = some p.rule ∧ p.spot = spot (i + j) := by
  induction l with
  | nil => simp [firstProblem.go]
  | cons a l ih =>
    intro i h
    simp only [firstProblem.go] at h
    cases ha : find a with
    | some rule =>
      simp only [ha, Option.some.injEq] at h
      subst h
      exact ⟨0, a, by simp, ha, by simp⟩
    | none =>
      simp only [ha] at h
      obtain ⟨j, b, hb, hr, hs⟩ := ih h
      exact ⟨j + 1, b, by simpa using hb, hr, by rw [hs]; congr 1; omega⟩

theorem firstProblem_some {find : α → Option Rule} {spot : Nat → Spot} {l : List α}
    {p : Problem} (h : firstProblem find spot l = some p) :
    ∃ j a, l[j]? = some a ∧ find a = some p.rule ∧ p.spot = spot j := by
  simpa using firstProblem_go_some h

theorem inOrder_cons_cons {a b : Nat} {l : List Nat} :
    InOrder (a :: b :: l) ↔ a < b ∧ InOrder (b :: l) := by
  simp only [InOrder, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨⟨ab, _⟩, rest⟩; exact ⟨ab, rest⟩
  · rintro ⟨ab, bl, l⟩; exact ⟨⟨ab, fun c hc => Nat.lt_trans ab (bl c hc)⟩, bl, l⟩

theorem orderProblem_go_none : ∀ {l : List Nat} {i : Nat},
    orderProblem.go i l = none ↔ InOrder l
  | [], _ => by simp [orderProblem.go, InOrder]
  | [_], _ => by simp [orderProblem.go, InOrder]
  | a :: b :: l, i => by
    rw [inOrder_cons_cons]
    simp only [orderProblem.go]
    split
    · rename_i lt; simp [lt, orderProblem_go_none]
    · rename_i lt; simp [lt]

theorem orderProblem_go_some : ∀ {l : List Nat} {i : Nat} {p : Problem},
    orderProblem.go i l = some p →
      ∃ j a b, l[j]? = some a ∧ l[j + 1]? = some b ∧ b ≤ a ∧ p = ⟨.repeatedId, .item (i + j)⟩
  | [], _, _, h => by simp [orderProblem.go] at h
  | [_], _, _, h => by simp [orderProblem.go] at h
  | a :: b :: l, i, p, h => by
    simp only [orderProblem.go] at h
    split at h
    · obtain ⟨j, c, d, hc, hd, le, rfl⟩ := orderProblem_go_some h
      refine ⟨j + 1, c, d, by simpa using hc, by simpa using hd, le, ?_⟩
      congr 2; omega
    · rename_i lt
      simp only [Option.some.injEq] at h
      exact ⟨0, a, b, by simp, by simp, Nat.le_of_not_lt lt, by simp [← h]⟩

theorem bodiesProblem_go_none {g : Graph} : ∀ {l : List Body} {i : Nat},
    bodiesProblem.go g i l = none ↔ ∀ body ∈ l, BodyOk g body
  | [], _ => by simp [bodiesProblem.go]
  | body :: l, i => by
    simp only [bodiesProblem.go, List.mem_cons, forall_eq_or_imp]
    split
    · rename_i owner
      rw [Option.or_eq_none_iff, firstProblem_none, bodiesProblem_go_none]
      simp only [callProblem_none]
      exact and_congr_left fun _ =>
        ⟨fun calls => ⟨has_iff.mp owner, calls⟩, fun ok => ok.calls⟩
    · rename_i owner
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun ok => absurd (has_iff.mpr ok.owner) owner

theorem bodiesProblem_go_some {g : Graph} : ∀ {l : List Body} {i : Nat} {p : Problem},
    bodiesProblem.go g i l = some p →
      ∃ j body, l[j]? = some body ∧
        ((p = ⟨.bodyWithoutFunction, .body (i + j)⟩ ∧ ¬ g.Has callable body.owner) ∨
        ∃ k call, body.calls[k]? = some call ∧ callBreaks g call p.rule ∧
          p.spot = .call (i + j) k)
  | [], _, _, h => by simp [bodiesProblem.go] at h
  | body :: l, i, p, h => by
    simp only [bodiesProblem.go] at h
    split at h
    · rw [Option.or_eq_some_iff] at h
      rcases h with h | ⟨_, h⟩
      · obtain ⟨k, call, hk, hr, hs⟩ := firstProblem_some h
        exact ⟨0, body, by simp, .inr ⟨k, call, hk, callProblem_some hr, by simpa using hs⟩⟩
      · obtain ⟨j, b, hb, rest⟩ := bodiesProblem_go_some h
        refine ⟨j + 1, b, by simpa using hb, ?_⟩
        have : i + (j + 1) = i + 1 + j := by omega
        rw [this]; exact rest
    · rename_i owner
      simp only [Option.some.injEq] at h
      exact ⟨0, body, by simp, .inl ⟨by simp [← h], fun has => owner (has_iff.mpr has)⟩⟩

/-! ## The whole check -/

theorem check_none {g : Graph} : check g = none ↔ Valid g := by
  simp only [check, Option.or_eq_none_iff, firstProblem_none, itemProblem_none,
    linkProblem_none, orderProblem, orderProblem_go_none, bodiesProblem, bodiesProblem_go_none]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem check_some {g : Graph} {p : Problem} (h : check g = some p) : p.IsReal g := by
  simp only [check, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩
  · obtain ⟨j, a, b, ha, hb, le, rfl⟩ := orderProblem_go_some h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨x, y, by omega, ?_, ?_, le⟩
    · simpa using hx
    · rw [Nat.add_comm]; exact hy
  · obtain ⟨j, item, hj, hr, hs⟩ := firstProblem_some h
    obtain ⟨rule, spot⟩ := p
    subst hs
    have breaks := itemProblem_some hr
    cases rule <;> first | exact ⟨item, hj, breaks⟩ | exact breaks.elim
  · obtain ⟨j, link, hj, hr, hs⟩ := firstProblem_some h
    obtain ⟨rule, spot⟩ := p
    subst hs
    have breaks := linkProblem_some hr
    cases rule <;> exact ⟨link, hj, breaks⟩
  · obtain ⟨j, body, hj, rest⟩ := bodiesProblem_go_some h
    obtain ⟨rule, spot⟩ := p
    rcases rest with ⟨same, owner⟩ | ⟨k, call, hk, breaks, hs⟩
    · simp only [Problem.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨body, by simpa using hj, rfl, owner⟩
    · simp only at hs breaks
      subst hs
      cases rule <;> exact ⟨body, call, by simpa using hj, hk, breaks⟩

end Venation
