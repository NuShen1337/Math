import Theoretical.Machines.BitOracle.NPProgramBridgeModel
import Theoretical.Hierarchy.Toda.TodaBatchModel

namespace NPOracle.RankTruncation.OracleMachine

open BitOracleTime RawSATBatch TodaExistential.Timed

def Small (L : List Bool → Prop) : Prop :=
  ∃ O, InNP O ∧ ∃ (c p : Polynomial Nat) (M : Inputs c.eval),
    Clock M ∧ RespectsGraph M O ∧
    (∀ w t, let B := M w t
            ¬ RankAtLeast B.graph B.output (topSystem B.q) (p.eval w.length+1)) ∧
    ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length))

def SmallTail (L : List Bool → Prop) : Prop :=
  ∃ O, InNP O ∧ ∃ (c p : Polynomial Nat) (M : Inputs c.eval),
    Clock M ∧ RespectsGraph M O ∧
    (∀ w : List Bool, 6 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).reaches O (p.eval w.length+1)) ≤ Fintype.card (Transcript (c.eval w.length))) ∧
    ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length))

def DeterministicBatch (L : List Bool → Prop) : Prop :=
  ∃ O, InNP O ∧ ∃ A : PolynomialSATBatchDecision, (∀ n, A.coins.eval n = 0) ∧
    ∀ w t, A.output (characteristic O) w t = characteristic L w

def SmallDeterministic (L : List Bool → Prop) : Prop :=
  ∃ O, InNP O ∧ ∃ (c p : Polynomial Nat) (M : Inputs c.eval),
    (∀ n, c.eval n = 0) ∧ Clock M ∧ RespectsGraph M O ∧
    (∀ w t, let B := M w t
            ¬ RankAtLeast B.graph B.output (topSystem B.q) (p.eval w.length+1)) ∧
    ∀ w t, (M w t).answer O = characteristic L w

end NPOracle.RankTruncation.OracleMachine
