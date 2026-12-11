import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Hierarchy.Advice.RepeatedOracle

namespace NPOracle

open BatchAdvice SATQueryCertificate

private theorem bounded_raw_sat (width : Nat) (word : List Bool) (fits : word.length ≤ width) :
    (∃ assignment : Transcript width, (RawSATBatch.paddedCircuit width word).eval assignment = true) ↔
      CircuitSATGeneratorTM.SAT word := by
  classical
  rw [← circuit_sat_bit_true, RawSATBatch.padded_circuit_sat_bit _ _ fits, RawSATBatch.answerBit, decide_eq_true_eq]

/-- Instantiate the three-block translate cover with raw SAT queries on
every adaptive history. Every witness has the same fixed width. Each
repeated execution uses only its own prior answer bits. -/
theorem raw_adaptive_sat_three_blocks {G : Type} [Group G] [Fintype G] {n : Nat}
    (coins witnessWidth : Nat) (hs : Fintype.card G ≤ 2 ^ coins) :
    ∀ (query : G → (i : Fin n) → History i → List Bool)
      (out : G → Transcript n → Bool) (answer : Bool),
      (∀ tape i past, (query tape i past).length ≤ witnessWidth) →
      3 * eventCount G (fun tape => out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card G →
      let k := coins + 100
      let slots := 2 * k * n
      let t := 2 * k * coins + 1
      let R := Fin (2 * k) → G
      let verify (tapes : R) (i : Fin slots) (past : History i) (w : Transcript witnessWidth) :=
        (RawSATBatch.paddedCircuit witnessWidth
          (query (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 (repeatedHistory i past))).eval w = true
      let report (tapes : R) (x : Transcript slots) : Bool :=
        decide (k < ∑ copy : Fin (2 * k), indicator (out (tapes copy) (repeatedTranscript x copy) = true) 1)
      (∃ shifts : Fin t → R, ∀ r (x : Fin t → Transcript slots) (yes : Fin t → Fin slots → Transcript witnessWidth),
        ∃ j : Fin t, ∃ refute : Option (Fin slots × Transcript witnessWidth),
          report (r * shifts j) (x j) = true ∨
          (¬ ∀ i, x j i = true → verify (r * shifts j) i (history (x j) i) (yes j i)) ∨
          match refute with
          | none => False
          | some (i, w) => x j i = false ∧ verify (r * shifts j) i (history (x j) i) w) ↔ answer = true := by
  classical
  intro query out answer fit error
  have norm := amplified_oracle_three_blocks_at (W := fun (_ : Fin n) => Transcript witnessWidth) coins (coins + 100) hs (by omega) (Nat.le_add_right _ _)
  dsimp only
  let check (tape : G) (i : Fin n) (past : History i) (w : Transcript witnessWidth) :=
    (RawSATBatch.paddedCircuit witnessWidth (query tape i past)).eval w = true
  have eq (tape : G) : (fun i past => ∃ w, check tape i past w) =
      fun i past => CircuitSATGeneratorTM.SAT (query tape i past) := by
    funext i past
    exact propext (bounded_raw_sat _ _ (fit tape i past))
  have err : 3 * eventCount G (fun tape => out tape (run (fun i past => ∃ w, check tape i past w)) ≠ answer) ≤ Fintype.card G := by
    simp only [eq]
    exact error
  have result := norm check out answer err
  dsimp only at result
  constructor
  · rintro ⟨translate, accepts⟩
    refine result.mp ⟨translate, fun r x yes => ?_⟩
    obtain ⟨j, counter, hc⟩ := accepts r x yes
    cases counter with
    | none => exact ⟨j, none, hc⟩
    | some s => exact ⟨j, some ⟨s.1, s.2⟩, hc⟩
  · intro yes
    obtain ⟨translate, accepts⟩ := result.mpr yes
    refine ⟨translate, fun r x all => ?_⟩
    obtain ⟨j, counter, hc⟩ := accepts r x all
    cases counter with
    | none => exact ⟨j, none, hc⟩
    | some s => exact ⟨j, some (s.1, s.2), hc⟩

/-- The fixed generator sees the original input, a random word, and
only the preceding answer bits in the current execution. -/
def generatedAdaptiveQuery (G : Generator) (input tape : List Bool) {i : Nat} (past : Transcript i) : List Bool :=
  G.query (frame input tape) (List.ofFn past)

theorem generated_adaptive_query_length (G : Generator) (input tape : List Bool) {n : Nat}
    (i : Fin n) (past : History i) :
    (generatedAdaptiveQuery G input tape past).length ≤
      G.queryClock.eval (4 * input.length + 2 * tape.length + n + 3) := by
  have localClock := generated_query_length G (frame input tape) (List.ofFn past)
  have length : (frame (frame input tape) (List.ofFn past)).length ≤ 4 * input.length + 2 * tape.length + n + 3 := by
    simp only [frame, List.length_append, ThresholdEncoding.unary_length, List.length_ofFn]
    have := i.isLt
    omega
  exact localClock.trans (RawSATBatch.nat_polynomial_eval_monotone _ length)

end NPOracle
