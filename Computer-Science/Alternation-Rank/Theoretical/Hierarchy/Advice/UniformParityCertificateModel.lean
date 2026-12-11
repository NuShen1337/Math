import Theoretical.Hierarchy.Advice.AdviceTableModel
import Theoretical.Hierarchy.Advice.UniformParityCheckModel

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

def Covers (cap : Nat → Nat) : Prop := ∀ w : List Bool,
  w.length ≤ cap w.length ∧
  ∀ (t : Transcript (coins w.length)) (i : Fin (slots w.length)),
    (query w t i).length ≤ cap w.length

variable (P : AdviceTable)

def pathLength (m n : Nat) := slots n + slots n * P.proofSize.eval m

abbrev Path (m n : Nat) := Transcript (pathLength P m n)

/-- A path contains the whole answer vector followed by one fixed-width
proof for each entry. The initial answer has a separate proof. -/
def pathOK (m : Nat) (a : P.RowsAt m) (w : List Bool) (b : Bool)
    (t : Transcript (coins w.length)) (path : Path P m w.length) : Bool :=
  let data := AdaptiveSATBlocks.readPair (m := slots w.length)
    (n := slots w.length * P.proofSize.eval m) path
  post w t b data.1 && (List.ofFn (fun i : Fin (slots w.length) =>
    P.check m a (query w t i) (data.1 i) (AdaptiveSATBlocks.readTable data.2 i))).all id

def Pass (m : Nat) (a : P.RowsAt m) (w : List Bool) (b : Bool)
    (t : Transcript (coins w.length)) : Prop :=
  ∃ path, pathOK P m a w b t path = true

def copies (m n : Nat) := P.length m + n + 2

def Survives (m : Nat) (a : P.RowsAt m) (w : List Bool) (b : Bool)
    (ts : Fin (copies P m w.length) → Transcript (coins w.length)) : Prop :=
  NoConflictingAnswers (P.check m a) ∧ (∃ y, P.check m a w b y = true) ∧
    ∀ i, Pass P m a w b (ts i)

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
