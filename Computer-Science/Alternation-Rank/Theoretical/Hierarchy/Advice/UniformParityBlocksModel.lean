import Theoretical.Hierarchy.Advice.UniformParityCertificateModel

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks PaddedBatch

variable (P : AdviceTable)

def publicBits (m n : Nat) := copies P m n * coins n

def proverBits (m n : Nat) :=
  P.length m + (P.proofSize.eval m + copies P m n * pathLength P m n)

def refuterBits (m : Nat) := (m+1) + (P.proofSize.eval m + P.proofSize.eval m)

def noConflict (m : Nat) (a : P.RowsAt m) (v : Transcript (refuterBits P m)) : Bool :=
  let z := readPair (m := m+1) (n := P.proofSize.eval m + P.proofSize.eval m) v
  let w := (Decode.address m z.1).val
  let pair := readPair (m := P.proofSize.eval m) (n := P.proofSize.eval m) z.2
  !(P.check m a w true pair.1 && P.check m a w false pair.2)

def allPaths (m : Nat) (a : P.RowsAt m) (w : List Bool) (b : Bool)
    (t : Transcript (publicBits P m w.length))
    (p : Transcript (copies P m w.length * pathLength P m w.length)) : Bool :=
  (List.ofFn (fun i : Fin (copies P m w.length) =>
    pathOK P m a w b (readTable t i) (readTable p i))).all id

def matrix (m : Nat) (w : List Bool) (b : Bool) (t : Transcript (publicBits P m w.length))
    (u : Transcript (proverBits P m w.length)) (v : Transcript (refuterBits P m)) : Bool :=
  let row := readPair (m := P.length m)
    (n := P.proofSize.eval m + copies P m w.length * pathLength P m w.length) u
  let cert := readPair (m := P.proofSize.eval m)
    (n := copies P m w.length * pathLength P m w.length) row.2
  P.check m row.1 w b cert.1 && allPaths P m row.1 w b t cert.2 && noConflict P m row.1 v

def Accepted (m : Nat) (w : List Bool) (b : Bool) (t : Transcript (publicBits P m w.length)) : Prop :=
  ∃ u, ∀ v, matrix P m w b t u v = true

abbrev Instance (cap : Nat → Nat) :=
  Σ w : List Bool, Bool × Transcript (publicBits P (cap w.length) w.length) ×
    Transcript (proverBits P (cap w.length) w.length) × Transcript (refuterBits P (cap w.length))

def encoded (cap : Nat → Nat) (z : Instance P cap) :=
  frame z.1 (z.2.1 :: frame (List.ofFn z.2.2.1) (frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2)))

def MatrixClock (cap : Nat → Nat) : Prop :=
  Counts (id : List Bool → List Bool) (fun w => publicBits P (cap w.length) w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => proverBits P (cap w.length) w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => refuterBits P (cap w.length)) ∧
  Tests (encoded P cap) (fun z => matrix P (cap z.1.length) z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
