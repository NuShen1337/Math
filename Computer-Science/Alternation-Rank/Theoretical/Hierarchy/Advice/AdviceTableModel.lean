import Theoretical.Hierarchy.Advice.TimedAdviceModel
import Theoretical.Hierarchy.Advice.CertifiedOracleCheckerModel

namespace NPOracle.TodaExistential.Timed

open BitOracleTime BitEmit SATQueryCertificate BinaryResidue AdaptiveSATBlocks OracleDecision

structure AdviceTable where
  advice : Polynomial Nat
  proofSize : Polynomial Nat
  verifier : Generator

namespace AdviceTable

variable (P : AdviceTable)

def Correct (L : List Bool → Prop) : Prop :=
  ∀ n : Nat, ∃ row : Transcript (P.advice.eval n), ∀ (x : Transcript n) (b : Bool),
    (∃ ev : Transcript (P.proofSize.eval n), P.verifier.generate
      (certificateInput (List.ofFn x) (List.ofFn row) b (List.ofFn ev)) = [true]) ↔
      b = characteristic L (List.ofFn x)

def length (m : Nat) := (m+1) * P.advice.eval m

abbrev RowsAt (m : Nat) := Transcript (P.length m)
abbrev ProofAt (m : Nat) := Transcript (P.proofSize.eval m)

/-- Each length through m has one padded row. An unsupported address
has no certificate for either bit. Only one local witness is needed. -/
def check (m : Nat) (a : P.RowsAt m) (w : List Bool) (b : Bool) (y : P.ProofAt m) : Bool :=
  if h : w.length ≤ m then
    let row := readTable (m := m+1) (n := P.advice.eval m) a ⟨w.length,Nat.lt_succ_of_le h⟩
    let r := (List.ofFn row).take (P.advice.eval w.length)
    let e := (List.ofFn y).take (P.proofSize.eval w.length)
    decide (P.verifier.generate (certificateInput w r b e) = [true])
  else false

def Exact (L : List Bool → Prop) (m : Nat) (a : P.RowsAt m) : Prop :=
  ∀ (w : List Bool), w.length ≤ m → ∀ b, (∃ y, P.check m a w b y = true) ↔ b = characteristic L w

end AdviceTable

end NPOracle.TodaExistential.Timed
