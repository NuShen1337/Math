import Theoretical.Witness.ProbabilityModel

namespace NPOracle

/-- A deterministic computation on a fixed tape, including adaptive oracle addresses. -/
inductive OracleDecision (Address Outcome : Type) where
  | result (value : Outcome)
  | ask (address : Address) (next : Bool → OracleDecision Address Outcome)

namespace OracleDecision

variable {Address Outcome : Type}

def eval (answer : Address → Bool) : OracleDecision Address Outcome → Outcome
  | .result x => x
  | .ask u next => eval answer (next (answer u))

def trace (answer : Address → Bool) : OracleDecision Address Outcome → List Address
  | .result _ => []
  | .ask u next => u :: trace answer (next (answer u))

end OracleDecision

inductive WitnessQuestion (labels marks : Nat) where
  | member (a : Address labels marks)
  | nondet (branches : List (Address labels marks × Bool) → Prop) (maxTests : Nat)
      (bounded : ∀ br, branches br → br.length ≤ maxTests)

def WitnessQuestion.cost {labels marks : Nat} : WitnessQuestion labels marks → Nat
  | .member _ => 1
  | .nondet _ t _ => t

def WitnessQuestion.truth {labels marks : Nat} (active : Fin labels → Prop)
    (z : Witnesses labels marks) : WitnessQuestion labels marks → Prop
  | .member a => Marked active z a
  | .nondet branches _ _ => BranchQuery branches (Marked active z)

def WitnessQuestion.monotoneTruth {labels marks : Nat} {S : Type}
    (le : S → S → Prop) (active : S → Fin labels → Prop)
    (F : S) (z : Witnesses labels marks) : WitnessQuestion labels marks → Prop
  | .member a => z a.1 = a.2
  | .nondet branches _ _ => SuccessorEnvelope le (fun H => BranchQuery branches (Marked (active H) z)) F

noncomputable def WitnessQuestion.answer {labels marks : Nat} (active : Fin labels → Prop)
    (z : Witnesses labels marks) (q : WitnessQuestion labels marks) : Bool :=
  @decide (q.truth active z) (Classical.propDecidable _)

noncomputable def WitnessQuestion.monotoneAnswer {labels marks : Nat} {S : Type}
    (le : S → S → Prop) (active : S → Fin labels → Prop) (F : S)
    (z : Witnesses labels marks) (q : WitnessQuestion labels marks) : Bool :=
  @decide (q.monotoneTruth le active F z) (Classical.propDecidable _)

def OrderedWitness.active {a : Nat} (k : Fin (a + 1)) (i : Fin a) : Prop :=
  i.val < k.val

end NPOracle
