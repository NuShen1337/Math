import Theoretical.Hierarchy.Toda.TodaAdviceCheckModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue OracleDecision

noncomputable section

variable (A : PolynomialSATBatchDecision)

abbrev Path (n : Nat) :=
  let q := wordParityQueryCountBound n
  Fin (q+1) × (Fin q → Bool × ProofTable A n)

def unpack {n : Nat} (p : Path A n) := (List.ofFn p.2).take p.1.val

/-- Choose the candidate table, a witness for the target, and a certified
path on each of the fixed checker tapes. -/
abbrev Claim (n : Nat) := Advice A n × ProofTable A n × (Fin (rounds A n) → Path A n)

/-- A single address with two conflicting certificates refutes the table. -/
abbrev Challenge (n : Nat) := ParityAdviceAddress n × ProofTable A n × ProofTable A n

def claimBits (n : Nat) :=
  adviceBits A n + proofBits A n + rounds A n * (wordParityQueryCountBound n * (2 + proofBits A n))

def challengeBits (n : Nat) := wordParityQueryLengthBound n + 1 + 2 * proofBits A n

variable (F : ∀ n, FieldEncoding n) {n : Nat}

def passes (tapes : Fin (rounds A n) → ParityAdviceTape n) (w : ParityAdviceAddress n) (guess : Bool)
    (u : Claim A n) (v : Challenge A n) : Bool :=
  let test := verify A F u.1
  test w guess u.2.1 &&
    (List.finRange (rounds A n)).all (fun j =>
      checkTranscript test (boundedParityDecision n w (tapes j)) (unpack A (u.2.2 j)) == some true) &&
    !(test v.1 true v.2.1 && test v.1 false v.2.2)

def TwoBlocks (n : Nat) (tapes : Fin (rounds A n) → ParityAdviceTape n) : Prop :=
  ∀ w : ParityAdviceAddress n, w.val.length ≤ n → ∀ b,
    ((∃ u, ∀ v, passes A F tapes w b u v = true) ↔ b = wordCircuitParity w.val) ∧
    ((∀ u, ∃ v, passes A F tapes w (!b) u v = false) ↔ b = wordCircuitParity w.val)

end

end NPOracle.TodaExistential.Timed.PaddedBatch
