import Theoretical.Quantum.OrderedPhaseModel
import Theoretical.Machines.Core.QueryEquivalenceModel

namespace NPOracle

/-- The sign bit of the character of an XOR shift of the response register. -/
def responseParity {k : Nat} (shift response : Fin k → Bool) : Bool :=
  (List.ofFn fun i => response i && shift i).foldr Bool.xor false

namespace QuantumQuery

variable {Q B : Type} {a k : Nat}

/-- A finite computation uses the specified widths before it stops. -/
def stoppedWidth (width : Nat → Nat) (rounds t : Nat) : Nat :=
  if t < rounds then width t else 0

def Batch.bitState (batch : Batch Q B k) (answer : Q → Bool)
    (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ B :=
  basisRelabel batch.layout.symm
    (basisPermutation (batchPermutation (answer ∘ batch.key)) (basisRelabel batch.layout x))

def Batch.responsePhase (batch : Batch Q B k) (answer : Q → Bool) (b : B) : Bool :=
  responseParity (fun i => answer (batch.key ((batch.layout b).1 i))) (batch.layout b).2.1

def Batch.thresholdCuts (batch : Batch (Fin (a + 2)) B k) (b : B) : List (ThresholdPhase a) :=
  List.ofFn fun i => (batch.key ((batch.layout b).1 i), (batch.layout b).2.1 i)

end QuantumQuery

namespace PhaseGram

def BitBatchGram {a : Nat} (m : Nat) (G : Fin (a + 1) → Fin (a + 1) → ℂ) : Prop :=
  ∃ (B : Type) (finite : Fintype B),
    letI := finite
    ∃ (batch : QuantumQuery.Batch (Fin (a + 2)) B m) (ψ : EuclideanSpace ℂ B),
      ‖ψ‖ = 1 ∧ ∀ i j, inner ℂ (batch.bitState (QuantumQuery.thresholdAnswer i) ψ)
        (batch.bitState (QuantumQuery.thresholdAnswer j) ψ) = G i j

end PhaseGram

end NPOracle
