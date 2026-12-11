import Theoretical.Hierarchy.Toda.TodaDecodeModel
import Theoretical.Hierarchy.Advice.UniformParityLineModel
import Theoretical.Hierarchy.Field.BinaryResidueCheckerModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

noncomputable section

abbrev degree (n : Nat) := degreeBound (parityConstraints n)
abbrev arity (n : Nat) := selectedParityFieldWidth n
abbrev copies (n : Nat) := parityRepeats n (arity n)
abbrev Dir (n : Nat) := Fin n → Coefficients (arity n)

variable (A : PolynomialSATBatchDecision)

abbrev trials (n : Nat) := adviceTapeCount n (positions A n)
abbrev block (n : Nat) := copies n * slots A (limit n)
abbrev seeds (n : Nat) := A.coins.eval (limit n)
abbrev Random (n : Nat) := Fin (copies n) → Transcript (seeds A n)
abbrev Sample (n : Nat) := Dir n × Random A n

def coordinate (n : Nat) (x : Transcript n) (d : Dir n) (j : Fin (degree n + 1)) (i : Fin (arity n)) :=
  parityPointQuery n (UniformLine.modulus n)
    (affinePointCode (UniformLine.modulus n) x (selectedParityNodes n j) d) i

def occurrence (n : Nat) (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)) :=
  let ji : Fin (degree n+1) × Fin (arity n * block A n) := finProdFinEquiv.symm k
  let ir : Fin (arity n) × Fin (block A n) := finProdFinEquiv.symm ji.2
  let rs : Fin (copies n) × Fin (slots A (limit n)) := finProdFinEquiv.symm ir.2
  query A (limit n) (coordinate n x u.1 ji.1 ir.1) (u.2 rs.1) rs.2

def votes (n : Nat) (w : List Bool) (t : Random A n) (answers : Transcript (block A n)) :=
  decide (amplificationCopies (parityErrorDenominator n (arity n)) <
    countBits (fun r => (simulator A (limit n)).output w (t r)
      (fun i => answers (finProdFinEquiv (r,i)))))

def samples (n : Nat) (x : Transcript n) (u : Sample A n) (mask : Transcript (positions A n))
    (j : Fin (degree n+1)) :=
  unpackParityPoint (fun i : Fin (arity n) => votes A n (coordinate n x u.1 j i) u.2
    (fun k => mask (finProdFinEquiv (j,finProdFinEquiv (i,k)))))

/-- The response must test the full interpolated field element. Wrong
masks can yield a value outside the embedded Boolean pair. -/
def prediction (n : Nat) (x : Transcript n) (u : Sample A n) (mask : Transcript (positions A n)) :=
  equalCodes (interpolateValue (UniformLine.modulus n) (selectedParityNodes n)
    (samples A n x u mask) (fun _ => 0)) (oneCoeffs (arity n))

def check (n : Nat) (x : Transcript n) (row : Row A n) (guess : Bool) (ev : Evidence A n) :=
  checkSATCertificates
    (fun j k => paddedCircuit (width A (limit n)) (occurrence A n x (row.1 j) k))
    (fun j => prediction A n x (row.1 j)) row.2.val guess ev.1 ev.2

def verifyBits (n : Nat) (x : Transcript n) (row : Transcript (rowBits A n)) (guess : Bool)
    (ev : Transcript (evidenceBits A n)) :=
  check A n x (Decode.row A n row) guess (Decode.evidence A n ev)

end

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
