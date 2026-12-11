import Theoretical.Hierarchy.Advice.UniformAdviceModel
import Theoretical.Hierarchy.Toda.TodaBatchModel

namespace NPOracle.TodaExistential.Timed

open SATQueryCertificate

def certificateInput (w row : List Bool) (guess : Bool) (ev : List Bool) :=
  frame w (frame row (guess :: ev))

/-- One polynomial-time verifier for both answers. The advice can
depend on the length alone. Each answer has its own existential witness. -/
def TwoSidedAdvice (L : List Bool → Prop) : Prop :=
  ∃ (a p : Polynomial Nat) (V : Generator), ∀ n : Nat,
    ∃ row : Transcript (a.eval n), ∀ (x : Transcript n) (b : Bool),
      (∃ ev : Transcript (p.eval n), V.generate
        (certificateInput (List.ofFn x) (List.ofFn row) b (List.ofFn ev)) = [true]) ↔
        b = BitOracleTime.characteristic L (List.ofFn x)

namespace PaddedBatch.Uniform

open BitEmit RawSATBatch

variable (A : PolynomialSATBatchDecision)

abbrev Data (a p : Nat → Nat) :=
  Σ n : Nat, Transcript n × Transcript (a n) × Bool × Transcript (p n)

def input {a p : Nat → Nat} (z : Data a p) :=
  certificateInput (List.ofFn z.2.1) (List.ofFn z.2.2.1) z.2.2.2.1 (List.ofFn z.2.2.2.2)

def RowClock : Prop :=
  Counts (id : List Bool → List Bool) (fun w => rowBits A w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => evidenceBits A w.length) ∧
  Tests (input (a := rowBits A) (p := evidenceBits A)) (fun z =>
    verifyBits A z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

end PaddedBatch.Uniform

end NPOracle.TodaExistential.Timed
