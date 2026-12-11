import Theoretical.Machines.Core.ClockedVerifierModel

namespace NPOracle.OracleDiagonal.ClockedVerifier

variable {C : Type}

private theorem agrees_cons (O : Oracle) (word : Word) (bit : Bool) (tail : Tests) :
    agrees O ((word, bit) :: tail) ↔ O word = bit ∧ agrees O tail := by
  constructor
  · intro h
    exact ⟨h _ (List.Mem.head _), fun test ht => h test (List.Mem.tail _ ht)⟩
  · rintro ⟨first, later⟩ test membership
    rcases List.mem_cons.mp membership with same | there
    · cases same
      exact first
    · exact later test there

private theorem compatible_prepend (O : Oracle) (word : Word) (bit : Bool) (histories : List Tests) :
    (∃ tests ∈ histories.map ((word, bit) :: ·), agrees O tests) ↔
      O word = bit ∧ ∃ tests ∈ histories, agrees O tests := by
  constructor
  · rintro ⟨_, mem, agree⟩
    obtain ⟨tests, member, rfl⟩ := List.mem_map.mp mem
    obtain ⟨first, rest⟩ := (agrees_cons O word bit tests).mp agree
    exact ⟨first, tests, member, rest⟩
  · rintro ⟨first, tests, member, rest⟩
    exact ⟨_, List.mem_map.mpr ⟨tests, member, rfl⟩, (agrees_cons O word bit tests).mpr ⟨first, rest⟩⟩

private theorem compatible_append (O : Oracle) (yes no : List Tests) :
    (∃ tests ∈ yes ++ no, agrees O tests) ↔
      (∃ tests ∈ yes, agrees O tests) ∨ (∃ tests ∈ no, agrees O tests) := by
  constructor
  · rintro ⟨tests, member, agree⟩
    exact (List.mem_append.mp member).imp
      (fun h => ⟨tests, h, agree⟩) (fun h => ⟨tests, h, agree⟩)
  · rintro (⟨tests, member, agree⟩ | ⟨tests, member, agree⟩)
    · exact ⟨tests, List.mem_append_left _ member, agree⟩
    · exact ⟨tests, List.mem_append_right _ member, agree⟩

/-- A successful verifier branch is exactly one enumerated answer
transcript compatible with the actual base oracle. -/
theorem accepts_iff_trace (step : Program C) (O : Oracle) (space time : Nat) (c : C) :
    accepts step O space time c ↔ ∃ tests ∈ traces step space time c, agrees O tests := by
  induction time generalizing c with
  | zero =>
    cases h : step c with
    | halt b => cases b <;> simp [accepts, traces, h, agrees]
    | continueAt | choose | ask => simp [accepts, traces, h]
  | succ time ih =>
    cases h : step c with
    | halt b => cases b <;> simp [accepts, traces, h, agrees]
    | continueAt next => simpa only [accepts, traces, h] using ih next
    | choose yes no =>
      simp only [accepts, traces, h, compatible_append, ← ih]
    | ask word yes no =>
      by_cases localWord : word.length ≤ space
      · simp only [accepts, traces, h, localWord, true_and, ite_true, compatible_append,
          compatible_prepend, ← ih]
        cases O word <;> simp
      · simp [accepts, traces, h, localWord]

/-- The transcript length counts membership accesses. No branch can have
more accesses than elapsed steps, and each address fits the space bound. -/
theorem trace_bounds (step : Program C) (space time : Nat) (c : C) (tests : Tests)
    (member : tests ∈ traces step space time c) :
    tests.length ≤ time ∧ ∀ item ∈ tests, item.1.length ≤ space := by
  induction time generalizing c tests with
  | zero =>
    cases h : step c with
    | halt b =>
      cases b <;> simp [traces, h] at member
      subst tests
      simp
    | continueAt | choose | ask => simp [traces, h] at member
  | succ time ih =>
    cases h : step c with
    | halt b =>
      cases b <;> simp [traces, h] at member
      subst tests
      simp
    | continueAt next =>
      have bound := ih next tests (by simpa [traces, h] using member)
      exact ⟨bound.1.trans time.le_succ, bound.2⟩
    | choose yes no =>
      have branch := List.mem_append.mp (show tests ∈ traces step space time yes ++ traces step space time no
        from by simpa [traces, h] using member)
      have bound := branch.elim (ih yes tests) (ih no tests)
      exact ⟨bound.1.trans time.le_succ, bound.2⟩
    | ask word yes no =>
      by_cases localWord : word.length ≤ space
      · simp only [traces, h, localWord, ite_true, List.mem_append] at member
        have prepend (branch : C) (bit : Bool)
            (mem : tests ∈ (traces step space time branch).map ((word, bit) :: ·)) :
            tests.length ≤ time + 1 ∧ ∀ item ∈ tests, item.1.length ≤ space := by
          obtain ⟨tail, tailMember, rfl⟩ := List.mem_map.mp mem
          obtain ⟨len, addresses⟩ := ih branch tail tailMember
          refine ⟨Nat.succ_le_succ len, ?_⟩
          intro item containing
          rcases List.mem_cons.mp containing with same | later
          · cases same
            exact localWord
          · exact addresses item later
        exact member.elim (prepend yes true) (prepend no false)
      · simp [traces, h, localWord] at member

theorem query_truth (step : Program C) (O : Oracle) (space time : Nat) (c : C) :
    (query step time space c).truth O ↔ accepts step O space time c := by
  rw [accepts_iff_trace]
  constructor
  · rintro ⟨tests, ⟨mem, _, _⟩, answer⟩
    exact ⟨tests, mem, answer⟩
  · rintro ⟨tests, member, consistent⟩
    obtain ⟨length, addresses⟩ := trace_bounds step space time c tests member
    exact ⟨tests, ⟨member, length, addresses⟩, consistent⟩

end NPOracle.OracleDiagonal.ClockedVerifier
