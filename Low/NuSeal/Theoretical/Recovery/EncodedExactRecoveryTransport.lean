import Theoretical.Recovery.EncodedExactRecoveryLaw
import Theoretical.Transfer.Encoded.EncodedOriginalSearchInstantiatedMain
import Theoretical.Transfer.Encoded.EncodedOriginalSearchClassicalInstantiatedMain

/-! Shape transport for exact recovery. The transported success event keeps
all honest samples, and its witness-search program is the actual adapter.
Functionality is transported from the same source evaluator. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedExactRecovery
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits

structure QuantumInstance (s m N rt st kw rw a cap : Nat) where
  graph : Compiler.EvaluatorGraph s a m
  ot : EncodedOTPrograms.Programs rt st kw rw
  recover : QuantumOracleBackend.Primitive (originalPublicWidth graph N kw) (retainedWidth graph N rt)
  source : QuantumOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) cap) s
  correct : ot.Correct

namespace QuantumInstance
variable {s m N rt st kw rw a cap : Nat}

def toOriginal (data : QuantumInstance s m N rt st kw rw a cap)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : cap=SourcePaddingCircuit.originalCapacity N hN) :
    QuantumInstance s m N rt st kw rw
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN) :=
  hc ▸ ha ▸ data

def toSearch (data : QuantumInstance s m N rt st kw rw a cap) :
    EncodedOriginalSearchAdmissions.Instance s m N rt st kw rw a cap :=
  ⟨data.graph, data.ot, quantumAdapter data.graph N kw (retainedTail data.graph N rt) data.recover,
    data.source, data.correct⟩

theorem toSearch_toOriginal (data : QuantumInstance s m N rt st kw rw a cap)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : cap=SourcePaddingCircuit.originalCapacity N hN) :
    (data.toOriginal hN ha hc).toSearch = data.toSearch.toOriginal hN ha hc := by
  subst a; subst cap; rfl

theorem transported_point_le (data : QuantumInstance s m N rt st kw rw a cap)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : cap=SourcePaddingCircuit.originalCapacity N hN)
    (hSource : SourceIOCorrect (SourcePaddingCircuit.run (ell := a) (gates := cap))
      (fun c : UniversalNand.Code (a+2) cap => data.source.law c.serialize.bits)
      (CompiledSourceRecovery.execute data.graph)) :
    let rd := data.toOriginal hN ha hc
    let sd := data.toSearch.toOriginal hN ha hc
    pointSuccess hN rd.graph (EncodedOriginalSearchSource.typedSourceIO hN rd.source)
      (rd.ot.toOT rd.correct).first (retainedTail rd.graph N rt) rd.recover.law ≤
    ((OriginalAlgorithms.fullKeyGen N hN sd.graph (OuterRT := Bits rt)
      (EncodedOriginalSearchSource.typedSourceIO hN sd.source)).map
      (OriginalAlgorithms.publicProjection N hN sd.graph (sd.ot.toOT sd.correct).first)).kernelAcceptance
      (EncodedOriginalSearchPublicT.test sd.graph N kw sd.search.law) := by
  subst a
  subst cap
  exact pointSuccess_le_quantum_search hN data.graph
    (EncodedOriginalSearchSource.typedSourceIO hN data.source)
    (data.ot.toOT data.correct).first (retainedTail data.graph N rt) hSource data.recover
end QuantumInstance

structure ClassicalInstance (s m N rt st kw rw a cap : Nat) where
  graph : Compiler.EvaluatorGraph s a m
  ot : EncodedOTPrograms.Programs rt st kw rw
  recover : ClassicalOracleBackend.Primitive (originalPublicWidth graph N kw) (retainedWidth graph N rt)
  source : ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) cap) s
  correct : ot.Correct

namespace ClassicalInstance
variable {s m N rt st kw rw a cap : Nat}

def toOriginal (data : ClassicalInstance s m N rt st kw rw a cap)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : cap=SourcePaddingCircuit.originalCapacity N hN) :
    ClassicalInstance s m N rt st kw rw
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN) :=
  hc ▸ ha ▸ data

def toSearch (data : ClassicalInstance s m N rt st kw rw a cap) :
    EncodedOriginalSearchClassicalAdmissions.Instance s m N rt st kw rw a cap :=
  ⟨data.graph, data.ot, classicalAdapter data.graph N kw (retainedTail data.graph N rt) data.recover,
    data.source, data.correct⟩

theorem toSearch_toOriginal (data : ClassicalInstance s m N rt st kw rw a cap)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : cap=SourcePaddingCircuit.originalCapacity N hN) :
    (data.toOriginal hN ha hc).toSearch = data.toSearch.toOriginal hN ha hc := by
  subst a; subst cap; rfl

theorem transported_point_le (data : ClassicalInstance s m N rt st kw rw a cap)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : cap=SourcePaddingCircuit.originalCapacity N hN)
    (hSource : SourceIOCorrect (SourcePaddingCircuit.run (ell := a) (gates := cap))
      (fun c : UniversalNand.Code (a+2) cap => data.source.law c.serialize.bits)
      (CompiledSourceRecovery.execute data.graph)) :
    let rd := data.toOriginal hN ha hc
    let sd := data.toSearch.toOriginal hN ha hc
    pointSuccess hN rd.graph (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical rd.source))
      (rd.ot.toOT rd.correct).first (retainedTail rd.graph N rt) rd.recover.law ≤
    ((OriginalAlgorithms.fullKeyGen N hN sd.graph (OuterRT := Bits rt)
      (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical sd.source))).map
      (OriginalAlgorithms.publicProjection N hN sd.graph (sd.ot.toOT sd.correct).first)).kernelAcceptance
      (EncodedOriginalSearchPublicT.test sd.graph N kw (QuantumOracleBackend.fromClassical sd.search).law) := by
  subst a
  subst cap
  change pointSuccess hN data.graph
    (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))
    (data.ot.toOT data.correct).first (retainedTail data.graph N rt) data.recover.law ≤
    ((OriginalAlgorithms.fullKeyGen N hN data.graph (OuterRT := Bits rt)
      (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))).map
      (OriginalAlgorithms.publicProjection N hN data.graph (data.ot.toOT data.correct).first)).kernelAcceptance
      (EncodedOriginalSearchPublicT.test data.graph N kw
        (QuantumOracleBackend.fromClassical (classicalAdapter data.graph N kw
          (retainedTail data.graph N rt) data.recover)).law)
  have hs : EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source) =
      (fun c => data.source.law c.serialize.bits) := by
    funext c
    exact QuantumOracleBackend.fromClassical_law data.source _
  have ha : (QuantumOracleBackend.fromClassical (classicalAdapter data.graph N kw
      (retainedTail data.graph N rt) data.recover)).law =
      (classicalAdapter data.graph N kw (retainedTail data.graph N rt) data.recover).law := by
    funext x
    exact QuantumOracleBackend.fromClassical_law _ x
  rw [hs, ha]
  exact pointSuccess_le_classical_search hN data.graph
    (fun c => data.source.law c.serialize.bits)
    (data.ot.toOT data.correct).first (retainedTail data.graph N rt) hSource data.recover
end ClassicalInstance
end NuSeal.EncodedExactRecovery
