import Paper.DecisionModel
import Paper.BalancedCapacity

open scoped BigOperators

namespace NPOracle

/-- Base-oracle accesses may be interleaved freely. Only nondeterministic
question batches consume the two indexed budgets. -/
inductive WitnessBatchPlan (labels marks : Nat) : Nat → Nat → Type where
  | stop {r m : Nat} (answer : Bool) : WitnessBatchPlan labels marks r m
  | direct {r m : Nat} (address : Address labels marks)
      (next : Bool → WitnessBatchPlan labels marks r m) : WitnessBatchPlan labels marks r m
  | batch {r m : Nat} (questions : List (WitnessQuestion labels marks))
      (next : List Bool → WitnessBatchPlan labels marks r m) :
      WitnessBatchPlan labels marks (r + 1) (questions.length + m)

namespace WitnessBatchPlan

variable {labels marks r m : Nat}

def askBatch (qs : List (WitnessQuestion labels marks))
    (next : List Bool → OracleDecision (WitnessQuestion labels marks) Bool) :
    OracleDecision (WitnessQuestion labels marks) Bool :=
  match qs with
  | [] => next []
  | q :: qs => .ask q (fun bit => askBatch qs (fun bits => next (bit :: bits)))

def tree : {r m : Nat} → WitnessBatchPlan labels marks r m → OracleDecision (WitnessQuestion labels marks) Bool
  | _, _, .stop b => .result b
  | _, _, .direct a next => .ask (.member a) (fun bit => tree (next bit))
  | _, _, .batch qs next => askBatch qs (fun bits => tree (next bits))

noncomputable def correctness {a : Nat} (active : Fin (a + 1) → Fin labels → Prop)
    (p : WitnessBatchPlan labels marks r m) (z : Witnesses labels marks) (i : Fin (a + 1)) : ℝ :=
  (indicator (p.tree.eval (fun q => q.answer (active i) z) = parityLabel i) 1 : Nat)

noncomputable def minimax (a k : Nat) : ℝ :=
  if a = 0 then 1
  else if (a - k) % 2 = 0 then ((a - (a - k) / 2 : Nat) : ℝ) / a
  else ((a + 1 - (a - k + 1) / 2 : Nat) : ℝ) / (a + 1)

end WitnessBatchPlan

end NPOracle
