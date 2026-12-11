import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksPacking
import Theoretical.Machines.Core.RawAdaptiveSATCover
import Theoretical.Hierarchy.Advice.StrictMajorityCompose

namespace NPOracle.AdaptiveSATBlocks

open BatchAdvice

private def typedCheck (s : Layout) (query : Query s) (out : Output s)
    (shifts : Fin s.shifts → Tapes s) (u : Universal s) (v : Response s) : Prop :=
  let (r, x, yes) := u
  let (j, refute) := v
  let shifted := r * shifts j
  report s out shifted (x j) = true ∨
    (¬ ∀ i, x j i = true → verify s query shifted i (history (x j) i) (yes j i) = true) ∨
    match refute with
    | none => False
    | some (i, w) => x j i = false ∧ verify s query shifted i (history (x j) i) w = true

private theorem check_decodes (s : Layout) (query : Query s) (out : Output s)
    (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize) :
    check s query out first second third = true ↔
      typedCheck s query out (readShifts s first) (readUniversal s second) (readResponse s third) := by
  unfold check typedCheck
  generalize readUniversal s second = u
  generalize readResponse s third = v
  obtain ⟨r, x, w⟩ := u
  obtain ⟨j, refute⟩ := v
  dsimp only
  let shifted := r * readShifts s first j
  let test i := !(x j i) || verify s query shifted i (history (x j) i) (w j i)
  have row i : test i = true ↔ x j i = true → verify s query shifted i (history (x j) i) (w j i) = true := by
    dsimp [test]
    cases x j i <;> simp
  have all : (List.finRange s.slots).all test = true ↔
      ∀ i, x j i = true → verify s query shifted i (history (x j) i) (w j i) = true := by
    simp [List.all_eq_true, row]
  have failed : (!((List.finRange s.slots).all test)) = true ↔
      ¬ ∀ i, x j i = true → verify s query shifted i (history (x j) i) (w j i) = true := by
    rw [← all]
    cases (List.finRange s.slots).all test <;> decide
  let refuteBit := match refute with
    | none => false
    | some (i, w) => !(x j i) && verify s query shifted i (history (x j) i) w
  have refutation : refuteBit = true ↔
      match refute with
      | none => False
      | some (i, w) => x j i = false ∧ verify s query shifted i (history (x j) i) w = true := by
    cases refute with
    | none => simp [refuteBit]
    | some p => obtain ⟨i, w⟩ := p; cases b : x j i <;> simp [refuteBit, b]
  change (report s out shifted (x j) || !(List.finRange s.slots).all test || refuteBit) = true ↔ _
  simp only [Bool.or_eq_true, failed, refutation, or_assoc]
  rfl

private theorem report_count (s : Layout) (out : Output s) (tapes : Tapes s) (x : Transcript s.slots) :
    report s out tapes x =
      decide (s.half < ∑ copy : Fin s.copies, indicator (out (tapes copy) (repeatedTranscript x copy) = true) 1) := by
  classical
  unfold report
  rw [StrictMajorityTM.count_true_sum, List.map_ofFn, List.sum_ofFn]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  cases b : out (tapes i) (repeatedTranscript x i) <;> simp [indicator, b]

/-- Three alternating binary blocks suffice for the amplified decision of
the adaptive raw SAT computation. The matrix operates on the serialized
bits, with a fixed quadratic number of shifts in the original coin count. -/
theorem raw_sat_three_binary_blocks (s : Layout) (query : Query s) (out : Output s) (answer : Bool)
    (fits : ∀ tape i past, (query tape i past).length ≤ s.witness)
    (error : 3 * eventCount (Tape s.coins) (fun tape =>
      out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
      Fintype.card (Tape s.coins)) :
    (∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
      check s query out first second third = true) ↔ answer = true := by
  have word_iff : (∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
      check s query out first second third = true) ↔
      ∃ shifts, ∀ u : Universal s, ∃ response, typedCheck s query out shifts u response := by
    constructor
    · rintro ⟨first, checkWord⟩
      refine ⟨readShifts s first, fun u => ?_⟩
      obtain ⟨second, rfl⟩ := readUniversal_onto s u
      obtain ⟨third, verified⟩ := checkWord second
      exact ⟨readResponse s third, (check_decodes s query out first second third).mp verified⟩
    · rintro ⟨shifts, checkDecoded⟩
      obtain ⟨first, rfl⟩ := readShifts_onto s shifts
      refine ⟨first, fun second => ?_⟩
      obtain ⟨response, verified⟩ := checkDecoded (readUniversal s second)
      obtain ⟨third, rfl⟩ := readResponse_onto s response
      exact ⟨third, (check_decodes s query out first second third).mpr verified⟩
  rw [word_iff]
  simp only [Prod.forall, Prod.exists, typedCheck]
  have h := raw_adaptive_sat_three_blocks s.coins s.witness (tape_card s.coins).le query out answer fits error
  dsimp only at h
  rw [← h]
  constructor
  · rintro ⟨shifts, accepts⟩
    refine ⟨shifts, fun r x yes => ?_⟩
    obtain ⟨j, refute, result⟩ := accepts r x yes
    refine ⟨j, refute, ?_⟩
    rw [report_count] at result
    rcases result with majority | invalid
    · exact Or.inl (decide_eq_true (of_decide_eq_true majority))
    · exact Or.inr (by cases refute <;> simpa only [verify] using invalid)
  · rintro ⟨shifts, accepts⟩
    refine ⟨shifts, fun r x yes => ?_⟩
    obtain ⟨j, refute, result⟩ := accepts r x yes
    refine ⟨j, refute, ?_⟩
    rw [report_count]
    rcases result with majority | invalid
    · exact Or.inl (decide_eq_true (of_decide_eq_true majority))
    · exact Or.inr (by cases refute <;> simpa only [verify] using invalid)

open Polynomial in
theorem block_sizes_polynomial (coins calls witness : Polynomial Nat) :
    ∃ p₁ p₂ p₃ : Polynomial Nat,
      ∀ length, let s : Layout := ⟨coins.eval length, calls.eval length, witness.eval length⟩
      s.firstSize = p₁.eval length ∧ s.secondSize = p₂.eval length ∧ s.thirdSize = p₃.eval length := by
  let copies := C 2 * (coins + C 100)
  let tape := copies * coins
  let shifts := tape + C 1
  let slots := copies * calls
  refine ⟨shifts * tape, tape + (shifts * slots + shifts * (slots * witness)),
    shifts + (slots + witness), fun length => ?_⟩
  simp [Layout.firstSize, Layout.secondSize, Layout.thirdSize, Layout.shifts, Layout.tapeSize, Layout.slots,
    Layout.copies, Layout.half, shifts, tape, slots, copies]

open SATQueryCertificate in
theorem uniform_query_bound (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    ∀ tape i past, (uniformQuery G coins calls input tape i past).length ≤ s.witness := by
  dsimp only
  intro tape i past
  have bound := generated_adaptive_query_length G input (tapeWord tape) i past
  simpa only [uniformQuery, generatedAdaptiveQuery, tapeWord, uniformLayout, List.length_ofFn] using bound

open SATQueryCertificate Polynomial in
theorem uniform_block_sizes (G : Generator) (coins calls : Polynomial Nat) :
    ∃ p₁ p₂ p₃ : Polynomial Nat,
      ∀ length, let s := uniformLayout G coins calls length
      s.firstSize = p₁.eval length ∧ s.secondSize = p₂.eval length ∧ s.thirdSize = p₃.eval length := by
  let witness := G.queryClock.comp (C 4 * X + C 2 * coins + calls + C 3)
  obtain ⟨p₁, p₂, p₃, sizes⟩ := block_sizes_polynomial coins calls witness
  refine ⟨p₁, p₂, p₃, fun length => ?_⟩
  simpa only [uniformLayout, witness, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] using sizes length

open SATQueryCertificate in
theorem generated_raw_sat_three_binary_blocks (G : Generator) (coins calls : Polynomial Nat)
    (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    let query := uniformQuery G coins calls input
    ∀ (out : Output s) (answer : Bool),
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        check s query out first second third = true) ↔ answer = true) :=
  fun out answer => raw_sat_three_binary_blocks _ _ out answer (uniform_query_bound G coins calls input)

end NPOracle.AdaptiveSATBlocks
