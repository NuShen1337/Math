import Theoretical.Hierarchy.FixedMod.FixedModUniformModel
import Theoretical.Hierarchy.FixedMod.FixedModFieldModel
import Theoretical.Hierarchy.Advice.TimedAdviceModel
import Theoretical.Hierarchy.Advice.AdviceTableModel
import Theoretical.Hierarchy.Advice.ShiftBatchModel
import Theoretical.Hierarchy.Advice.PublicProofModel
import Theoretical.Hierarchy.Advice.PrefixZeroErrorModel
import Theoretical.Hierarchy.Toda.TodaSecondLevelModel
import Theoretical.Hierarchy.Toda.TodaPaddedBatchModel
import Theoretical.Hierarchy.Toda.TodaDecodeModel
import Theoretical.Machines.SAT.RawSATBatchRepeatModel
import Theoretical.Hierarchy.Advice.BatchSATCertificateModel
import Theoretical.Hierarchy.Advice.CertifiedOracleCheckerModel
import Theoretical.Hierarchy.Advice.RandomQueryModel

namespace NPOracle.FixedModH2

open TodaExistential.Timed PrefixSearch FixedModUniform FixedModField
  BatchAdvice RawSATBatch PaddedBatch AdaptiveSATBlocks LocalArithmetization
  RawParityWitnessVerifierTM

/-! ### Target hierarchy equalities and Arvind–Köbler lowness interfaces -/

/-- The H1 equalities at the third level of the polynomial hierarchy. -/
def H1Equalities : Prop :=
  InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP ∧
  InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree

/-- The full H2 equalities collapsing `PH` to the second level and `ZPP^NP`. -/
def H2Equalities : Prop :=
  InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo ∧ InPiTwo = RestartSAT ∧
  RestartSAT = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP

/-- `O` is low for `Σ₂^p` in the sense that every language having a clocked
two-sided `ShiftBatch` reduction to `O` (i.e. in `BP · O`) lies in `Σ₂^p`. -/
def LowForSigmaTwo (O : List Bool → Prop) : Prop :=
  ∀ L, (∃ B : ShiftBatch, B.Clocked ∧ B.Both O L) → InSigmaTwo L

/-- General Arvind–Köbler (2002) `NPMV/poly` lowness hypothesis: every
uniformly checkable language in `NP/poly ∩ coNP/poly` is low for `Σ₂^p`. -/
def AKLownessHypothesis : Prop :=
  ∀ O, UniformCheckable O → TwoSidedAdvice O → LowForSigmaTwo O

/-- Prime-modulus specialization of the Arvind–Köbler lowness hypothesis. -/
def PrimeAKLownessHypothesis : Prop :=
  ∀ p, p.Prime → UniformCheckable (modLanguage p) →
    TwoSidedAdvice (modLanguage p) → LowForSigmaTwo (modLanguage p)

/-- Direct `ShiftBatch`-to-`Σ₂^p` lowness hypothesis on prime moduli. -/
def ShiftAKLownessHypothesis : Prop :=
  ∀ p, p.Prime → TwoSidedAdvice (modLanguage p) → LowForSigmaTwo (modLanguage p)

/-- Direct `PH`-to-`Σ₂^p` collapse hypothesis from checkability and two-sided
advice on `modLanguage p`. -/
def PHAKLownessHypothesis : Prop :=
  ∀ p, p.Prime → TwoSidedAdvice (modLanguage p) →
    UniformCheckable (modLanguage p) → ∀ K, InPH K → InSigmaTwo K

/-! ### Packing parameters for `TwoSidedAdvice (modLanguage p)` -/

section AdvicePack
noncomputable section

variable (p : Nat) (A : PolynomialSATBatchDecision) (cap : Polynomial Nat)

abbrev modBudget (n : Nat) : Nat :=
  100 * (modDegree n + 1) * (lineWidth p n * p)

abbrev modHalfCopies (n : Nat) : Nat :=
  amplificationCopies (modBudget p n)

abbrev modCopies (n : Nat) : Nat :=
  2 * modHalfCopies p n

abbrev modSeeds (n : Nat) : Nat :=
  A.coins.eval (cap.eval n)

abbrev modSingleBlock (n : Nat) : Nat :=
  modCopies p n * slots A (cap.eval n)

abbrev modCoordBlock (n : Nat) : Nat :=
  lineWidth p n * p * modSingleBlock p A cap n

abbrev modPositions (n : Nat) : Nat :=
  (modDegree n + 1) * modCoordBlock p A cap n

abbrev modTrials (n : Nat) : Nat :=
  adviceTapeCount n (modPositions p A cap n)

abbrev modDirBits (n : Nat) : Nat :=
  n * (lineWidth p n * dBits p)

abbrev modSampleBits (n : Nat) : Nat :=
  modDirBits p n + modCopies p n * modSeeds A cap n

abbrev modRowBits (n : Nat) : Nat :=
  modTrials p A cap n * modSampleBits p A cap n +
    modTrials p A cap n * modPositions p A cap n

abbrev modMaskBits (n : Nat) : Nat :=
  modTrials p A cap n * modPositions p A cap n

abbrev modAssignBits (n : Nat) : Nat :=
  modMaskBits p A cap n * width A (cap.eval n)

abbrev modEvidenceBits (n : Nat) : Nat :=
  modMaskBits p A cap n + modAssignBits p A cap n

abbrev modDir (n : Nat) := Fin n → Coeffs p (lineWidth p n)

abbrev modRandom (n : Nat) := Fin (modCopies p n) → Transcript (modSeeds A cap n)

def decodeDir (n : Nat) (bs : Transcript (modDirBits p n)) : modDir p n :=
  fun i => decodeCoeffs p (lineWidth p n) (readTable bs i)

def decodeSample (n : Nat) (bs : Transcript (modSampleBits p A cap n)) :
    modDir p n × modRandom p A cap n :=
  let pr := readPair bs
  (decodeDir p n pr.1, fun r => readTable pr.2 r)

def decodeRow (n : Nat) (bs : Transcript (modRowBits p A cap n)) :
    (Fin (modTrials p A cap n) → modDir p n × modRandom p A cap n) ×
      Fin (modTrials p A cap n * modPositions p A cap n + 1) :=
  let pr := readPair bs
  (fun j => decodeSample p A cap n (readTable pr.1 j), Decode.unary _ pr.2)

def decodeEvidence (n : Nat) (bs : Transcript (modEvidenceBits p A cap n)) :
    (Fin (modTrials p A cap n) → Transcript (modPositions p A cap n)) ×
      (Fin (modTrials p A cap n) → Fin (modPositions p A cap n) → Transcript (width A (cap.eval n))) :=
  let pr := readPair bs
  (fun j => readTable pr.1 j, fun j k => readTable pr.2 (finProdFinEquiv (j, k)))

end
end AdvicePack

/-! ### Packing parameters for Adleman transfer along a `RandomReduction` -/

section RandAdvicePack

variable (P : AdviceTable) (coins cap : Polynomial Nat)

abbrev randHalf (n : Nat) : Nat := 8 * (n + 2)

abbrev randCopies (n : Nat) : Nat := 2 * randHalf n

abbrev randRowBits (n : Nat) : Nat :=
  randCopies n * coins.eval n + P.length (cap.eval n)

abbrev randProofBits (n : Nat) : Nat :=
  randCopies n * (1 + P.proofSize.eval (cap.eval n))

end RandAdvicePack

/-! ### Packing parameters for single-valued `OneBatchChecker` covering -/

section CoverPack

variable (P : AdviceTable) (cCoins cSlots : Nat → Nat) (cCap : Polynomial Nat)

abbrev coverCopies (n : Nat) : Nat := P.length (cCap.eval n) + n + 3

abbrev coverPublicBits (n : Nat) : Nat := coverCopies P cCap n * cCoins n

abbrev coverProofBits (n : Nat) : Nat :=
  P.length (cCap.eval n) +
    P.proofSize.eval (cCap.eval n) +
    coverCopies P cCap n * (cSlots n * (1 + P.proofSize.eval (cCap.eval n)))

end CoverPack

end NPOracle.FixedModH2
