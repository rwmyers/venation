import Venation.Calls

namespace Venation

/-! ## Subclasses -/

theorem mem_nextBelow {classes : List Class} {found : List Nat} {c : Class} :
    c ∈ nextBelow classes found ↔
      c ∈ classes ∧ c.id ∉ found ∧ ∃ base ∈ c.bases, base ∈ found := by
  simp [nextBelow]

theorem withBelow_grows (classes : List Class) (found : List Nat) :
    ∀ c ∈ found, c ∈ withBelow classes found := by
  induction found using withBelow.induct classes with
  | case1 found done => rw [withBelow, ite_eq_left done]; exact fun _ h => h
  | case2 found more ih =>
    rw [withBelow, ite_eq_right more]
    exact fun c h => ih c (List.mem_append_left _ h)

theorem withBelow_sound (classes : List Class) (top : Nat) (found : List Nat)
    (h : ∀ c ∈ found, c = top ∨ Below classes top c) :
    ∀ c ∈ withBelow classes found, c = top ∨ Below classes top c := by
  induction found using withBelow.induct classes with
  | case1 found done => rw [withBelow, ite_eq_left done]; exact h
  | case2 found more ih =>
    rw [withBelow, ite_eq_right more]
    apply ih
    intro c hc
    rcases List.mem_append.mp hc with old | new
    · exact h c old
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp new
      obtain ⟨here, _, base, hb, hf⟩ := mem_nextBelow.mp hd
      rcases h base hf with rfl | under
      · exact .inr (.direct here hb)
      · exact .inr (.further under here hb)

/-- When it ends, nothing below is missing. -/
theorem withBelow_closed (classes : List Class) (found : List Nat) :
    ∀ c ∈ classes, (∃ base ∈ c.bases, base ∈ withBelow classes found) →
      c.id ∈ withBelow classes found := by
  induction found using withBelow.induct classes with
  | case1 found done =>
    rw [withBelow, ite_eq_left done]
    intro c hc base
    apply Classical.byContradiction
    intro missing
    have : c ∈ nextBelow classes found := mem_nextBelow.mpr ⟨hc, missing, base⟩
    simp [done] at this
  | case2 found more ih => rw [withBelow, ite_eq_right more]; exact ih

theorem mem_below {classes : List Class} {top c : Nat} :
    c ∈ below classes top ↔ Below classes top c ∧ c ≠ top := by
  simp only [below, List.mem_filter, bne_iff_ne, ne_eq]
  refine and_congr_left fun ne => ⟨fun h => ?_, fun h => ?_⟩
  · exact (withBelow_sound classes top [top] (by simp) c h).resolve_left ne
  · clear ne
    induction h with
    | direct hc hb =>
      exact withBelow_closed _ _ _ hc ⟨top, hb, withBelow_grows _ _ _ (by simp)⟩
    | further _ hc hb ih => exact withBelow_closed _ _ _ hc ⟨_, hb, ih⟩

theorem isBelow_iff {p : Program} {f : Function} {top : Nat} :
    f.isBelow p top = true ↔ ∃ c ∈ f.owner, Below p.classes top c ∧ c ≠ top := by
  cases h : f.owner <;> simp [Function.isBelow, h, mem_below]

/-! ## The decision -/

theorem mem_named {p : Program} {found : Found} {f : Function} :
    f ∈ named p found ↔ f ∈ p.functions ∧ f.id ∈ found.functions := by
  simp [named]

theorem mem_instead {p : Program} {found : Found} {f : Function} :
    f ∈ instead p found ↔ f ∈ p.functions ∧ f.id ∉ found.functions ∧
      (∃ base ∈ named p found, f.overrides base = true) ∧
      ∃ top ∈ found.receivers, ∃ c ∈ f.owner, Below p.classes top c ∧ c ≠ top := by
  simp only [instead, List.mem_filter, Bool.and_eq_true, List.any_eq_true, isBelow_iff,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]

theorem length_one {l : List α} (some_ : l ≠ []) (few : ¬ 1 < l.length) : ∃ a, l = [a] := by
  match l with
  | [] => exact absurd rfl some_
  | [a] => exact ⟨a, rfl⟩
  | _ :: _ :: _ => simp at few

theorem decideCall_certain {p : Program} {found : Found}
    (h : (decideCall p found).certainty = .certain) :
    ∃ f ∈ p.functions, (decideCall p found).targets = [f.id] ∧ f.id ∈ found.functions ∧
      found.byEnding = false ∧ (found.exact = true ∨ f.isVirtual p = false) := by
  unfold decideCall at h ⊢
  simp only at h ⊢
  split at h
  · simp at h
  · rename_i some_
    split at h
    · simp at h
    · rename_i notVirtual
      split at h
      · simp at h
      · rename_i few
        split at h
        · simp at h
        · rename_i whole
          rw [ite_eq_right some_, ite_eq_right notVirtual, ite_eq_right few, ite_eq_right whole]
          obtain ⟨f, hf⟩ : ∃ f, named p found = [f] :=
            length_one (by simpa using some_) (by simpa using few)
          have mem : f ∈ named p found := by simp [hf]
          refine ⟨f, (mem_named.mp mem).1, by simp [hf], (mem_named.mp mem).2,
            by simpa using whole, ?_⟩
          cases he : found.exact with
          | true => exact .inl rfl
          | false => exact .inr (by simpa [hf, he] using notVirtual)

/-- The guess for a virtual call is the only one that gives this reason. -/
theorem decideCall_virtual {p : Program} {found : Found}
    (h : (decideCall p found).reason = some .virtual) :
    (decideCall p found).targets =
      (named p found).map (·.id) ++ (instead p found).map (·.id) := by
  unfold decideCall at h ⊢
  simp only at h ⊢
  split at h
  · simp at h
  · rename_i some_
    split at h
    · rename_i virtual
      rw [ite_eq_right some_, ite_eq_left virtual]
    · split at h
      · simp at h
      · split at h <;> simp at h

theorem decideCall_ok (p : Program) (found : Found) :
    CertaintyOk (decideCall p found).certainty (decideCall p found).targets.length
      (decideCall p found).reason.isSome := by
  unfold decideCall
  simp only
  split
  · simp [CertaintyOk]
  · rename_i some_
    have pos : 1 ≤ ((named p found).map (·.id)).length :=
      List.length_pos_iff.mpr some_
    split
    · simp only [CertaintyOk, List.length_append, Option.isSome_some, and_true]; omega
    · split
      · simp only [CertaintyOk, Option.isSome_some, and_true]; omega
      · split
        · simp only [CertaintyOk, Option.isSome_some, and_true]; omega
        · simp only [CertaintyOk]; omega

theorem decideCall_nodup {p : Program} {found : Found}
    (ids : InOrder (p.functions.map (·.id))) : (decideCall p found).targets.Nodup := by
  have once : ∀ test : Function → Bool, ((p.functions.filter test).map (·.id)).Nodup := by
    intro test
    exact (ids.sublist (List.filter_sublist.map _)).imp Nat.ne_of_lt
  unfold decideCall
  simp only
  split
  · simp
  · split
    · refine List.nodup_append.mpr ⟨once _, once _, ?_⟩
      intro a ha b hb same
      subst same
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      obtain ⟨g, hg, same⟩ := List.mem_map.mp hb
      have := (mem_instead.mp hg).2.1
      rw [same] at this
      exact this (mem_named.mp hf).2
    · split
      · exact once _
      · split <;> exact once _

theorem decideLink_certain {reach : Reach} (h : (decideLink reach).1 = .certain) :
    ∃ c, reach.classes = [c] ∧ reach.generic = false ∧ reach.byEnding = false := by
  unfold decideLink at h
  split at h
  · simp at h
  · rename_i some_
    split at h
    · simp at h
    · rename_i generic
      split at h
      · simp at h
      · rename_i few
        split at h
        · simp at h
        · rename_i whole
          obtain ⟨c, hc⟩ := length_one some_ few
          exact ⟨c, hc, by simpa using generic, by simpa using whole⟩

end Venation
