import Theoretical.Machines.Core.ThresholdEncodingModel
import Theoretical.Tiling.TilingVerifierModel

namespace NPOracle.ThresholdEncoding

def checkWitness {n : Nat} (k : Nat) (G : CertificateVerifier.Signs n) (out legal : Transcript n → Bool)
    (bits : List Bool) : Bool :=
  if k < 2 ^ n ∧ bits.length = (k + 1) * n then
    CertificateVerifier.check (k := k) G out legal (readTable bits)
  else false

def Instance.replyCount (I : Instance) : Nat := I.queries + if I.lastBit then 1 else 0

def checkInstance (I : Instance) (bits : List Bool) : Bool :=
  if I.lastBit then
    checkWitness I.threshold (FinalOutput.extendSigns I.signs) FinalOutput.out
      (FinalOutput.certifiedBit (I.formula.eval ·)) bits
  else checkWitness I.threshold I.signs (I.formula.eval ·) (fun _ => true) bits

/-- Invalid instance encodings are rejected before reading the certificate. -/
def checkEncoding (input witness : List Bool) : Bool :=
  match readInstance input with
  | some I => checkInstance I witness
  | none => false

end NPOracle.ThresholdEncoding
