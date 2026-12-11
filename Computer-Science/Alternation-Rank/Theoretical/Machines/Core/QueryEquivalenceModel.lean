import Theoretical.Quantum.CoherentModel
import Statement

namespace NPOracle

namespace QuantumQuery

/-- Each stage has finite, coherently retained address labels. The key
specifies which oracle question each label asks. -/
structure Batch (Q B : Type) (width : Nat) where
  Label : Type
  Work : Type
  layout : B ≃ BatchBasis Label Work width
  key : Label → Q

structure Plan (Q B : Type) [Fintype B] (width : Nat → Nat) where
  initial : EuclideanSpace ℂ B
  initial_unit : ‖initial‖ = 1
  batch : (i : Nat) → Batch Q B (width i)
  post : Nat → EuclideanSpace ℂ B → EuclideanSpace ℂ B
  post_isometry : ∀ i, Isometry (post i)
  post_zero : ∀ i, post i 0 = 0
  output : B → Bool

namespace Plan

variable {Q B : Type} [Fintype B] {width : Nat → Nat}

def step (P : Plan Q B width) (i : Nat) (answer : Q → Bool)
    (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ B :=
  let batch := P.batch i
  P.post i (basisRelabel batch.layout.symm
    (basisPermutation (batchPermutation (answer ∘ batch.key)) (basisRelabel batch.layout x)))

def state (P : Plan Q B width) (stages : Nat) (answer : Q → Bool) : EuclideanSpace ℂ B :=
  runPrefix P.step (fun _ => P.initial) stages answer

end Plan

def Achieves {S Q : Type} (answer : S → Q → Bool) (goal : S → Bool)
    (width : Nat → Nat) (stages : Nat) (p : ℝ) : Prop :=
  ∃ (B : Type) (finite : Fintype B) (P : @Plan Q B finite width),
    ∀ s, p ≤ @eventProbability B finite (fun b => P.output b = goal s) (P.state stages (answer s))

abbrev MonotoneQuestion {n : Nat} (G : SignedDAG n) :=
  {q : CompatibleSystem G → Bool // MonoSystemQuery q}

def thresholdAnswer {a : Nat} (i : Fin (a + 1)) (cut : Fin (a + 2)) : Bool :=
  decide (cut.val ≤ i.val)

end QuantumQuery

end NPOracle
