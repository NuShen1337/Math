import Theoretical.Transfer.Encoded.EncodedOriginalClassicalCrypto
import Theoretical.Recovery.EncodedOriginalRecoveryAdmitted

/-! Honest classical source data with quantum attack programs and exact equality transport. The complete graph,
program and source record moves together; its quantum inclusion is the exact
record already used by the original semantic finite main theorem. -/
noncomputable section
namespace NuSeal.EncodedINDNativeData
open EncodedOracleDAG EncodedOriginalClassicalCrypto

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

end NuSeal.EncodedINDNativeData

#print axioms NuSeal.EncodedINDNativeData.Instance
#print axioms NuSeal.EncodedINDNativeData.Instance.toQuantum
#print axioms NuSeal.EncodedINDNativeData.Instance.toOriginal
#print axioms NuSeal.EncodedINDNativeData.Instance.toOriginal_toQuantum
