import Theoretical.Quantum.CoherentModel
import Paper.DecisionModel

namespace NPOracle

variable {B : Type} [Fintype B] {labels marks : Nat}

/-- An input-independent layout of the query registers for one batch. The
workspace retains any coherent labels used to identify the queries. -/
structure WitnessBatch (B : Type) (labels marks : Nat) where
  Address : Type
  Workspace : Type
  width : Nat
  layout : B ≃ BatchBasis Address Workspace width
  question : Address → WitnessQuestion labels marks
  budget : Nat
  bounded : ∀ a, (question a).cost ≤ budget

namespace WitnessBatch

noncomputable instance batchBasisFintype (batch : WitnessBatch B labels marks) :
    Fintype (BatchBasis batch.Address batch.Workspace batch.width) :=
  Fintype.ofEquiv B batch.layout

def applyAnswers (batch : WitnessBatch B labels marks) (answer : batch.Address → Bool)
    (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ B :=
  basisRelabel batch.layout.symm
    (basisPermutation (batchPermutation answer) (basisRelabel batch.layout x))

end WitnessBatch

/-- A fixed quantum schedule with a unitary layout at each stage. Arbitrary
input-independent isometries preserve the state norm between queries. -/
structure WitnessSchedule (B : Type) [Fintype B] (labels marks : Nat) where
  initial : EuclideanSpace ℂ B
  initial_unit : ‖initial‖ = 1
  batch : Nat → WitnessBatch B labels marks
  post : Nat → EuclideanSpace ℂ B → EuclideanSpace ℂ B
  post_isometry : ∀ i, Isometry (post i)
  post_zero : ∀ i, post i 0 = 0

namespace WitnessSchedule

variable {S : Type}

noncomputable def original (schedule : WitnessSchedule B labels marks) (active : Fin labels → Prop)
    (i : Nat) (z : Witnesses labels marks) (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ B :=
  schedule.post i ((schedule.batch i).applyAnswers (fun a => ((schedule.batch i).question a).answer active z) x)

noncomputable def simulate (schedule : WitnessSchedule B labels marks) (le : S → S → Prop)
    (active : S → Fin labels → Prop) (F : S)
    (i : Nat) (z : Witnesses labels marks) (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ B :=
  schedule.post i ((schedule.batch i).applyAnswers
    (fun a => ((schedule.batch i).question a).monotoneAnswer le active F z) x)

end WitnessSchedule

end NPOracle
