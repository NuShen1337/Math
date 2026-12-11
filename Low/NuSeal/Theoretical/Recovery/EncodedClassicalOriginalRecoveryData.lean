import Theoretical.Transfer.Classical.EncodedClassicalOriginalPrograms
import Theoretical.Recovery.EncodedOriginalRecoveryAdmitted

/-! Classical source data and exact equality transport. The complete graph,
program and source record moves together; its quantum inclusion is the exact
record already used by the original semantic finite main theorem. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalRecoveryData
open EncodedOracleDAG EncodedClassicalOriginalPrograms

structure Instance
    (s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat) where
  graph : Compiler.EvaluatorGraph s a m
  programs : Programs graph N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth
  source : ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s
  correct : programs.outer.Correct

namespace Instance
variable {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat}

def toQuantum
    (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity) :
    EncodedOriginalPrimitiveAdmissions.ReceiverInstance
      s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity :=
  ⟨data.graph,data.programs.toQuantum,QuantumOracleBackend.fromClassical data.source,data.correct⟩

def toOriginal
    (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN) :=
  hc ▸ ha ▸ data

theorem toOriginal_toQuantum
    (data : Instance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    (data.toOriginal hN ha hc).toQuantum = data.toQuantum.toOriginal hN ha hc := by
  subst a
  subst capacity
  rfl

end Instance

variable {s m r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (image : ∀ N, EncodedOTPrograms.Programs (r N) (imageST N) (k N) (imageResponse N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (image N).firstCircuit.gates
    (outerRT N) (outerST N) (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hcorrect : ∀ N, (p N).outer.Correct)

def originalData (N : Nat) (hN : 16 ≤ N) :=
  (Instance.mk (g N) (p N) (sourceIO N) (hcorrect N)).toOriginal hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])

theorem originalData_toQuantum (N : Nat) (hN : 16 ≤ N) :
    (originalData g image p sourceIO hcorrect N hN).toQuantum =
      EncodedOriginalRecoveryAdmitted.originalData g image (fun N => (p N).toCrypto)
        sourceIO hcorrect N hN := by
  exact Instance.toOriginal_toQuantum _ _ _ _

end NuSeal.EncodedClassicalOriginalRecoveryData

#print axioms NuSeal.EncodedClassicalOriginalRecoveryData.Instance
#print axioms NuSeal.EncodedClassicalOriginalRecoveryData.Instance.toQuantum
#print axioms NuSeal.EncodedClassicalOriginalRecoveryData.Instance.toOriginal
#print axioms NuSeal.EncodedClassicalOriginalRecoveryData.Instance.toOriginal_toQuantum
#print axioms NuSeal.EncodedClassicalOriginalRecoveryData.originalData
#print axioms NuSeal.EncodedClassicalOriginalRecoveryData.originalData_toQuantum
