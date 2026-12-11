import Theoretical.Quantum.OrderedAdversaryModel
import Theoretical.Quantum.PhaseGramModel
import Theoretical.Quantum.ResponsePhaseModel
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators ComplexOrder

namespace NPOracle.OrderedGramSDP

open OrderedAdversary PhaseGram QuantumQuery

abbrev RankMatrix (a : Nat) := Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ

/-- Conjugate a matrix by the diagonal sign matrix of a phase word. -/
def twistGram {a : Nat} (word : Fin (a + 1) → Bool) (M : RankMatrix a) : RankMatrix a :=
  Matrix.of fun i j => if Bool.xor (word i) (word j) then -M i j else M i j

structure FeasiblePoint (a : Nat) (width : Nat → Nat) (rounds : Nat) (p : ℝ) where
  gram : Fin (rounds + 1) → RankMatrix a
  sector : (t : Fin rounds) → LegalWord a (width t.val) → RankMatrix a
  measurement : Bool → RankMatrix a
  start : ∀ i j, gram 0 i j = 1
  sector_psd : ∀ t w, (sector t w).PosSemidef
  split : ∀ t, ∑ w, sector t w = gram t.castSucc
  queried : ∀ t, ∑ w, twistGram w.val (sector t w) = gram t.succ
  measurement_psd : ∀ b, (measurement b).PosSemidef
  measurement_sum : ∑ b, measurement b = gram (Fin.last rounds)
  success : ∀ i, p ≤ (measurement (parityLabel i) i i).re

def PhaseAchieves (a : Nat) (width : Nat → Nat) (rounds : Nat) (p : ℝ) : Prop :=
  ∃ (B : Type) (finite : Fintype B),
    letI := finite
    ∃ (plan : PhasePlan B a width) (out : B → Bool),
      ∀ i, p ≤ eventProbability (fun b => out b = parityLabel i) (plan.state rounds i)

/-- Fixed-schedule bit-query success with complex-linear intermediate isometries. -/
def LinearBitAchieves (a : Nat) (width : Nat → Nat) (rounds : Nat) (p : ℝ) : Prop :=
  ∃ (B : Type) (finite : Fintype B),
    letI := finite
    ∃ plan : Plan (Fin (a + 2)) B (stoppedWidth width rounds),
      (∃ gates : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B),
        ∀ t < rounds, ∀ x, gates t x = plan.post t x) ∧
      ∀ i, p ≤ eventProbability (fun b => plan.output b = parityLabel i) (plan.state rounds (thresholdAnswer i))

end NPOracle.OrderedGramSDP
