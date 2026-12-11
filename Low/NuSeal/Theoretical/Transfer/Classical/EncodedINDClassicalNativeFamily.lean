import Theoretical.Transfer.Classical.EncodedINDClassicalNativeTransport
import Theoretical.Transfer.Classical.EncodedClassicalOriginalInstantiatedMain

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The fixed honest native configuration, empty classical H, and the actual
fresh two-stage NAND family. The ordinary IND experiment is defined on the
same full original KeyGen law used by T2, with all equality transport explicit. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedINDClassicalNative.Family
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms
open EncodedINDClassical EncodedClassicalOriginalRecoveryData

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

abbrev publicWidth := EncodedClassicalOriginalInstantiatedMain.publicWidth
  obfuscate hObfuscate evaluator ot

abbrev ciphertextWidth (N : Nat) :=
  payloadWidth (graph obfuscate hObfuscate evaluator ot N) N *
    cipherWidth (graph obfuscate hObfuscate evaluator ot N) N (ot.receiverTape (otRole N))
      (nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
      (ot.responseWidth (otRole N))

def prepare (N : Nat) := emptyDescription (publicWidth obfuscate hObfuscate evaluator ot N)

def source := EncodedClassicalOriginalNativeMain.sourceAlgorithms
  (IOFamily.standard obfuscate hObfuscate)
  (configuration obfuscate hObfuscate evaluator ot).sourceRole
  (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
  (configuration obfuscate hObfuscate evaluator ot).sourceGateFits

def programs (fresh : ∀ N, ClassicalOracleBackend.Primitive
    ((publicWidth obfuscate hObfuscate evaluator ot N+0)+
      ciphertextWidth obfuscate hObfuscate evaluator ot N) 1) :=
  EncodedClassicalOriginalNativeMain.programs ot (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole otRole otRole
    (configuration obfuscate hObfuscate evaluator ot).gcRole
    (graph obfuscate hObfuscate evaluator ot)
    (configuration obfuscate hObfuscate evaluator ot).gcInputFits
    (configuration obfuscate hObfuscate evaluator ot).gcGateFits
    (prepare obfuscate hObfuscate evaluator ot) fresh

variable {stateWidth : Nat → Nat}
  (A : ∀ N, Adversary (publicWidth obfuscate hObfuscate evaluator ot N+0)
    (ciphertextWidth obfuscate hObfuscate evaluator ot N) (stateWidth N))

def baseData (N : Nat) :=
  Instance.mk (graph obfuscate hObfuscate evaluator ot N)
    (programs obfuscate hObfuscate evaluator ot (fun N => (A N).fresh) N)
    (source obfuscate hObfuscate evaluator ot N) (ot.correct (otRole N))

def originalData (N : Nat) (hN : 16≤N) :=
  (baseData obfuscate hObfuscate evaluator ot A N).toOriginal hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])

def originalAttack (N : Nat) (hN : 16≤N) :=
  Data.transportAttack (baseData obfuscate hObfuscate evaluator ot A N) (A N) hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])

/-- Independent definition of ordinary IND: A1 chooses two classical bits;
the full original encryption law encrypts the indexed bit, then A2 receives
the same sampled private classical state. No decoder advantage defines it. -/
def advantageAt (N : Nat) (hN : 16≤N) : ℝ :=
  Data.indMean hN (originalData obfuscate hObfuscate evaluator ot A N hN)
    ((ot.programs (otRole N)).toCircuitOT (ot.correct (otRole N)))
    (originalAttack obfuscate hObfuscate evaluator ot A N hN)

def advantage (N : Nat) : ℝ :=
  if hN : 16≤N then advantageAt obfuscate hObfuscate evaluator ot A N hN else 0

/-- One nonuniform advice bit for the entire security index, fixed before keys. -/
def sign (N : Nat) : Bool := decide (advantage obfuscate hObfuscate evaluator ot A N<0)

def fresh (N : Nat) := (A N).orientedFresh (sign obfuscate hObfuscate evaluator ot A N)

theorem prepare_polynomial (hA : Adversary.Polynomial A) :
    ClassicalOracleBackend.PolynomialFamily (prepare obfuscate hObfuscate evaluator ot) := by
  apply emptyDescription_polynomial
  simpa only [Nat.add_zero] using hA.1

theorem fresh_polynomial (hA : Adversary.Polynomial A) :
    ClassicalOracleBackend.PolynomialFamily (fresh obfuscate hObfuscate evaluator ot A) :=
  Adversary.orientedFresh_polynomial A hA _

theorem originalData_oriented (flip : Nat → Bool) (N : Nat) (hN : 16≤N) :
    EncodedClassicalOriginalRecoveryAdmitted.originalData
      (graph obfuscate hObfuscate evaluator ot)
      (fun N => ot.programs (otRole N))
      (programs obfuscate hObfuscate evaluator ot (fun N => (A N).orientedFresh (flip N)))
      (source obfuscate hObfuscate evaluator ot) (fun N => ot.correct (otRole N)) N hN =
    (Data.withIND (originalData obfuscate hObfuscate evaluator ot A N hN)
      (originalAttack obfuscate hObfuscate evaluator ot A N hN) (flip N)).toQuantum := by
  let ha : SourceProgramSerialization.sourceFamilyLength N=SourcePaddingCircuit.originalLength N hN := by
    simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN]
  let hc : SourceProgramSerialization.sourceFamilyCapacity N=SourcePaddingCircuit.originalCapacity N hN := by
    simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN]
  calc
    _ = ((Data.withIND (baseData obfuscate hObfuscate evaluator ot A N) (A N) (flip N)).toOriginal
        hN ha hc).toQuantum := (Instance.toOriginal_toQuantum _ hN ha hc).symm
    _ = _ := by rw [Data.toOriginal_withIND]; rfl

end NuSeal.EncodedINDClassicalNative.Family

#print axioms NuSeal.EncodedINDClassicalNative.Family.advantageAt
#print axioms NuSeal.EncodedINDClassicalNative.Family.prepare_polynomial
#print axioms NuSeal.EncodedINDClassicalNative.Family.fresh_polynomial
#print axioms NuSeal.EncodedINDClassicalNative.Family.originalData_oriented
