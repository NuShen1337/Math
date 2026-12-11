import Theoretical.Witness.LayerQueryModel
import Theoretical.Witness.OrderedLayerModel
import Theoretical.Witness.QuantumLayerModel

open scoped BigOperators

namespace NPOracle

namespace OracleDiagonal

structure LayerBatch (B : Type) where
  Label : Type
  Work : Type
  width : Nat
  layout : B ≃ BatchBasis Label Work width
  question : Label → LayerQuery
  budget : Nat
  bounded : ∀ u, (question u).budget ≤ budget

/-- One finite clocked execution on a unary input, with a fixed layout and
an oracle-independent isometry between each pair of query stages. -/
structure LayerTrial (B : Type) [Fintype B] where
  initial : EuclideanSpace ℂ B
  initial_unit : ‖initial‖ = 1
  batch : Nat → LayerBatch B
  post : Nat → EuclideanSpace ℂ B → EuclideanSpace ℂ B
  post_isometry : ∀ t, Isometry (post t)
  post_zero : ∀ t, post t 0 = 0
  output : B → Bool
  stages : Nat
  clock : Nat
  local_queries : ∀ t < stages, ∀ u, ((batch t).question u).clock ≤ clock
  direct : Nat → Bool
  members : ∀ t, direct t = true → ∀ u, ∃ w, (batch t).question u = .member w

namespace LayerTrial

variable {B : Type} [Fintype B]

noncomputable def step (trial : LayerTrial B) (t : Nat) (O : Oracle)
    (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ B :=
  let batch := trial.batch t
  trial.post t (basisRelabel batch.layout.symm
    (basisPermutation (batchPermutation (fun u => (batch.question u).answer O))
      (basisRelabel batch.layout x)))

noncomputable def state (trial : LayerTrial B) (t : Nat) (O : Oracle) : EuclideanSpace ℂ B :=
  runPrefix trial.step (fun _ => trial.initial) t O

noncomputable def score (trial : LayerTrial B) (q : Nat) (O : Oracle) : ℝ :=
  eventProbability (fun b => trial.output b = orderedLayerLabel q O) (trial.state trial.stages O)

def paidWidth (trial : LayerTrial B) (t : Nat) : Nat :=
  if trial.direct t then 0 else (trial.batch t).width

/-- The number of nonempty NP batches. Direct membership stages do not enter
this count. -/
def paidRounds (trial : LayerTrial B) : Nat :=
  ((Finset.range trial.stages).filter fun t => 0 < trial.paidWidth t).card

noncomputable def replacementLoss (trial : LayerTrial B) (q : Nat) : ℝ :=
  ∑ t ∈ Finset.range trial.stages,
    2 * Real.sqrt ((trial.batch t).width * ((trial.batch t).budget : ℝ) / (2 ^ (4 * q) : Nat))

end LayerTrial

/-- A randomized finite clocked computation samples its branch independently of the oracle. -/
noncomputable def mixedTrialScore {S : Type} [Fintype S]
    {B : S → Type} [∀ s, Fintype (B s)] (prior : S → ℝ)
    (trial : ∀ s, LayerTrial (B s)) (q : Nat) (O : Oracle) : ℝ :=
  ∑ s, prior s * (trial s).score q O

end OracleDiagonal

end NPOracle
