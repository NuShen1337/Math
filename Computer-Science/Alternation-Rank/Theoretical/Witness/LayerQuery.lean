import Theoretical.Witness.LayerQueryModel
import Theoretical.Witness.HiddenLayerDiagonal
import Theoretical.Witness.WitnessProbability

namespace NPOracle

namespace OracleDiagonal

namespace LayerQuery

theorem answer_length_local (Q : LayerQuery) : LengthLocal Q.clock (fun O => Q.answer O) := by
  intro left right he
  apply decide_eq_decide.mpr
  cases Q with
  | member w =>
    change left w = true ↔ right w = true
    rw [he w (Nat.le_refl _)]
  | nondet branches budget clock bounded localTests =>
    exact Iff.of_eq (branch_check_length_local clock branches localTests left right he)

private noncomputable def decode (q : Nat) (w : Word) : Option (LayerAddress q) :=
  @dite _ (∃ addr, encodeLayerAddress q addr = w) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

private theorem decode_some {q : Nat} {w : Word} {addr : LayerAddress q}
    (h : decode q w = some addr) : encodeLayerAddress q addr = w := by
  unfold decode at h
  split at h
  · rename_i he
    rw [Option.some.inj h |> Eq.symm]
    exact Classical.choose_spec he
  · contradiction

private theorem decode_none {q : Nat} {w : Word} (h : decode q w = none) :
    ¬ ∃ addr, encodeLayerAddress q addr = w := by
  intro he
  simp [decode, he] at h

private def background (q : Nat) (bg : Oracle) (w : Word) : Bool :=
  if layer w = q then false else bg w

private theorem installed_some {q : Nat} {w : Word} {addr : LayerAddress q}
    (h : decode q w = some addr) (bg : Oracle) (active : Fin (2 ^ q - 1) → Prop)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    install q bg (witnessPayload q active z) w = true ↔ Marked active z addr := by
  rw [← decode_some h]
  exact witnessPayload_answer q (Nat.sub_le _ _) (le_refl _) active z bg addr.1 addr.2

private theorem installed_none {q : Nat} {w : Word} (h : decode q w = none) (bg : Oracle)
    (active : Fin (2 ^ q - 1) → Prop) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    install q bg (witnessPayload q active z) w = background q bg w := by
  by_cases htag : layer w = q
  · rw [install, background, ite_eq_left htag, ite_eq_left htag, witnessPayload]
    apply @decide_eq_false _ (Classical.propDecidable _)
    rintro ⟨i, _, hword⟩
    exact decode_none h ⟨(i, z i), hword.symm⟩
  · simp [install, background, htag]

private noncomputable def projectTests (q : Nat) (bg : Oracle) :
    List (Word × Bool) → Option (List (LayerAddress q × Bool))
  | [] => some []
  | (w, bit) :: rest =>
    match decode q w with
    | some addr => (projectTests q bg rest).map ((addr, bit) :: ·)
    | none => if background q bg w = bit then projectTests q bg rest else none

private theorem projectTests_length (q : Nat) (bg : Oracle) {raw : List (Word × Bool)}
    {tests : List (LayerAddress q × Bool)} (hp : projectTests q bg raw = some tests) :
    tests.length ≤ raw.length := by
  induction raw generalizing tests with
  | nil => simp [projectTests] at hp; simp [← hp]
  | cons raw rest ih =>
    rcases raw with ⟨w, bit⟩
    cases hdec : decode q w with
    | none =>
      by_cases hb : background q bg w = bit
      · simp only [projectTests, hdec, hb, ite_true] at hp
        simpa only [List.length_cons] using (ih hp).trans (Nat.le_succ _)
      · simp [projectTests, hdec, hb] at hp
    | some addr =>
      cases ht : projectTests q bg rest with
      | none => simp [projectTests, hdec, ht] at hp
      | some tail =>
        simp only [projectTests, hdec, ht, Option.map_some, Option.some.injEq] at hp
        subst tests
        simp only [List.length_cons, Nat.add_le_add_iff_right]
        exact ih ht

private theorem projected_tests_truth {q : Nat} (bg : Oracle) (active : Fin (2 ^ q - 1) → Prop)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (raw : List (Word × Bool)) :
    (∃ tests, projectTests q bg raw = some tests ∧
      ∀ test ∈ tests, Marked active z test.1 ↔ test.2 = true) ↔
    (∀ test ∈ raw, install q bg (witnessPayload q active z) test.1 = test.2) := by
  induction raw with
  | nil => simp [projectTests]
  | cons raw rest ih =>
    rcases raw with ⟨w, bit⟩
    cases hd : decode q w with
    | none =>
      rw [List.forall_mem_cons, installed_none hd bg active z]
      by_cases hb : background q bg w = bit
      · simpa only [projectTests, hd, hb, ite_true, true_and] using ih
      · simp [projectTests, hd, hb]
    | some addr =>
      have hb : (Marked active z addr ↔ bit = true) ↔
          install q bg (witnessPayload q active z) w = bit := by
        rw [← installed_some hd bg active z]
        cases bit <;> cases install q bg (witnessPayload q active z) w <;> simp
      cases ht : projectTests q bg rest with
      | none =>
        have hbad : ¬ (∀ test ∈ rest, install q bg (witnessPayload q active z) test.1 = test.2) := by
          intro h
          obtain ⟨tests, he, _⟩ := ih.mpr h
          rw [ht] at he
          contradiction
        simp only [projectTests, hd, ht, Option.map_none, reduceCtorEq, false_and, exists_false,
          List.forall_mem_cons, hbad, and_false]
      | some tail =>
        simp only [List.forall_mem_cons, ht, Option.some.injEq, exists_eq_left'] at ih ⊢
        simp only [projectTests, hd, ht, Option.map_some, Option.some.injEq, exists_eq_left',
          List.forall_mem_cons, hb]
        rw [ih]

/-- Interpret a raw query on the current layer. Positive and negative
tests outside that layer evaluate in the fixed background. -/
noncomputable def compile (q : Nat) (bg : Oracle) :
    LayerQuery → WitnessQuestion (2 ^ q - 1) (2 ^ (4 * q))
  | .member w =>
    match decode q w with
    | some addr => .member addr
    | none => .nondet (fun tests => tests = [] ∧ background q bg w = true) 0 (by
        rintro tests ⟨rfl, _⟩
        rfl)
  | .nondet branches budget _ bounded _ =>
    .nondet (fun tests => ∃ raw, branches raw ∧ projectTests q bg raw = some tests) budget
      (fun _ ⟨raw, hr, hp⟩ => (projectTests_length q bg hp).trans (bounded raw hr))

theorem compile_cost (q : Nat) (bg : Oracle) (Q : LayerQuery) :
    (Q.compile q bg).cost ≤ Q.budget := by
  cases Q with
  | member w => cases h : decode q w <;> simp [compile, h, budget, WitnessQuestion.cost]
  | nondet => rfl

theorem compile_answer (q : Nat) (bg : Oracle) (Q : LayerQuery)
    (active : Fin (2 ^ q - 1) → Prop) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    (Q.compile q bg).answer active z = Q.answer (install q bg (witnessPayload q active z)) := by
  apply decide_eq_decide.mpr
  cases Q with
  | member w =>
    cases h : decode q w with
    | none =>
      simp only [compile, h, WitnessQuestion.truth, truth, installed_none h bg active z, BranchQuery]
      constructor
      · rintro ⟨_, ⟨_, htrue⟩, _⟩
        exact htrue
      · intro hb
        exact ⟨[], ⟨rfl, hb⟩, fun _ h => False.elim (List.not_mem_nil h)⟩
    | some addr => simpa only [compile, h, WitnessQuestion.truth, truth] using
        (installed_some h bg active z).symm
  | nondet branches budget clock bounded localTests =>
    simp only [compile, WitnessQuestion.truth, truth, BranchQuery]
    constructor
    · rintro ⟨tests, ⟨raw, hr, hp⟩, htests⟩
      exact ⟨raw, hr, (projected_tests_truth bg active z raw).mp ⟨tests, hp, htests⟩⟩
    · rintro ⟨raw, hr, htests⟩
      obtain ⟨tests, hp, ht⟩ := (projected_tests_truth bg active z raw).mpr htests
      exact ⟨tests, ⟨raw, hr, hp⟩, ht⟩

theorem compile_member_independent (q : Nat) (bg : Oracle) (w : Word)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (i : Fin ((2 ^ q - 1) + 1)) :
    ((LayerQuery.member w).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z =
      ((LayerQuery.member w).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active 0 z := by
  cases h : decode q w with
  | some addr => simp [compile, h, WitnessQuestion.monotoneAnswer, WitnessQuestion.monotoneTruth]
  | none =>
    have hbase (j : Fin ((2 ^ q - 1) + 1)) :
        ((LayerQuery.member w).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active j z =
          background q bg w := by
      apply Bool.eq_iff_iff.mpr
      change (@decide _ (Classical.propDecidable _) = true) ↔ _
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      simp only [compile, h, WitnessQuestion.monotoneTruth, SuccessorEnvelope, BranchQuery]
      constructor
      · intro henvelope
        obtain ⟨_, ⟨_, he⟩, _⟩ := henvelope j le_rfl
        exact he
      · intro he _ _
        exact ⟨[], ⟨rfl, he⟩, fun _ htest => False.elim (List.not_mem_nil htest)⟩
    rw [hbase i, hbase 0]

end LayerQuery

end OracleDiagonal

end NPOracle
