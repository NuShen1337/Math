import Theoretical.Machines.BitOracle.BitOracleThreeVotes
import Theoretical.Hierarchy.Advice.PolynomialSATBatchDecisionModel

namespace NPOracle.BitOracleRepeat

open Polynomial BitOracleTime RawSATBatch

/-- Repetition does not require a bound on the number of queries in a
child's batch beyond its existing clock. The list is shared by all
oracles, even though the answer can depend on every reply. -/
private theorem repeat_decision (A : PolynomialSATBatchDecision) (r : Polynomial Nat)
    (L : List Bool → Prop) (factor : Polynomial Nat)
    (err : ∀ word : List Bool,
      let n := word.length
      let count := r.eval n * A.coins.eval n
      factor.eval n * eventCount (Transcript count) (fun tape =>
        majorityVote (A.output answerBit word) (splitTapes tape) ≠ characteristic L word) ≤
        Fintype.card (Transcript count)) :
    ∃ B : PolynomialSATBatchDecision,
      B.machine = machine A.machine A.coins r ∧ B.coins = r * A.coins ∧ B.time = clock A.machine A.coins r A.time ∧
      ∀ word : List Bool, factor.eval word.length * eventCount (Transcript (B.coins.eval word.length))
        (fun tape => B.output answerBit word tape ≠ characteristic L word) ≤
          Fintype.card (Transcript (B.coins.eval word.length)) := by
  let R := machine A.machine A.coins r
  let t := clock A.machine A.coins r A.time
  have packed (word : List Bool) :
      let n := word.length
      let size := (r*A.coins).eval n
      ∃ (qs : Transcript size → List (List Bool)) (out : (List Bool → Bool) → Transcript size → Bool),
        (∀ O tape, Reports R O (beforeInput word tape) (t.eval n) (qs tape) (out O tape)) ∧
        factor.eval n * eventCount (Transcript size) (fun tape => out answerBit tape ≠ characteristic L word) ≤
          Fintype.card (Transcript size) := by
    dsimp only
    rw [eval_mul]
    refine ⟨fun tape => (List.finRange (r.eval word.length)).flatMap fun i =>
      A.batch word (splitTapes tape i),fun O tape => majorityVote (A.output O word) (splitTapes tape),?_,err word⟩
    intro O tape
    exact run_tape_trace A.machine A.coins r O A.time word (A.output O word) (A.batch word) (A.runs O word) tape
  dsimp only at packed
  choose qs out run correct using packed
  let B : PolynomialSATBatchDecision := {
    machine := R
    coins := r*A.coins
    time := t
    batch := qs
    output := fun O word => out word O
    runs := fun O word => run word O }
  exact ⟨B,rfl,rfl,rfl,correct⟩

theorem batch_amplify (A : PolynomialSATBatchDecision) (L : List Bool → Prop)
    (h : ∀ word : List Bool, 3 * eventCount (Transcript (A.coins.eval word.length))
      (fun tape => A.output answerBit word tape ≠ characteristic L word) ≤ Fintype.card (Transcript (A.coins.eval word.length)))
    (budget : Polynomial Nat) (positive : ∀ n, 0 < budget.eval n) :
    let r := C 2 * (C 8 * budget)
    ∃ B : PolynomialSATBatchDecision,
      B.machine = machine A.machine A.coins r ∧ B.coins = r * A.coins ∧ B.time = clock A.machine A.coins r A.time ∧
      ∀ word : List Bool, budget.eval word.length * eventCount (Transcript (B.coins.eval word.length))
        (fun tape => B.output answerBit word tape ≠ characteristic L word) ≤
          Fintype.card (Transcript (B.coins.eval word.length)) := by
  apply repeat_decision
  intro word
  dsimp only
  rw [eval_mul,eval_mul,eval_C,eval_C]
  exact error_bound _ _ _ (positive _) (h word)

theorem batch_restore (A : PolynomialSATBatchDecision) (L : List Bool → Prop)
    (h : ∀ word : List Bool, 8 * eventCount (Transcript (A.coins.eval word.length))
      (fun tape => A.output answerBit word tape ≠ characteristic L word) ≤
        3 * Fintype.card (Transcript (A.coins.eval word.length))) : BPPWithSATBatch L := by
  have err (word : List Bool) :
      let n := word.length
      let count := (C 3 : Polynomial Nat).eval n * A.coins.eval n
      (C 3 : Polynomial Nat).eval n * eventCount (Transcript count) (fun tape =>
        majorityVote (A.output answerBit word) (splitTapes tape) ≠ characteristic L word) ≤
        Fintype.card (Transcript count) := by
    dsimp only
    rw [eval_C]
    let e := splitTapes (copies := 3) (coins := A.coins.eval word.length)
    let bad := fun ts : Fin 3 → Transcript (A.coins.eval word.length) =>
      majorityVote (A.output answerBit word) ts ≠ characteristic L word
    have same : eventCount _ (fun tape => bad (e tape)) = eventCount _ bad := by
      rw [eventCount_card,eventCount_card,Nat.card_congr (e.subtypeEquivOfSubtype (p := bad))]
    change 3 * eventCount _ (fun tape => bad (e tape)) ≤ Fintype.card (Transcript (3*A.coins.eval word.length))
    rw [same,Fintype.card_congr e]
    exact three_votes _ _ (h word)
  obtain ⟨B,_,_,_,correct⟩ := repeat_decision A (C 3) L (C 3) err
  refine ⟨B,fun w => ?_⟩
  simpa only [eval_C] using correct w

end NPOracle.BitOracleRepeat
