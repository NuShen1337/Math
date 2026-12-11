import Theoretical.Machines.BitOracle.BitEmitModel
import Theoretical.Hierarchy.Advice.ParityBatchOneQueryModel

namespace NPOracle.BitEmit

open ThresholdEncoding ParityBatchOneQuery

def indexOnes : BitStream.Table :=
  ⟨Bool, inferInstance, true, fun reading b =>
    (reading && b, if reading && b then some true else none), fun _ => none⟩

/-- Local access to the unmodified circuit. On input unary(i) ++ w
the same machine emits the formula of gate i, with its original indices. -/
def GateWriter {n : List Bool → Nat} (C : ∀ w, BooleanCircuit (n w)) : Prop :=
  ∃ G : SATQueryCertificate.Generator, ∀ w (i : Fin (C w).gateCount),
    G.generate (unary i.val ++ w) = encodeFormula ((C w).gate i)

def satCode {n : Nat} (C : BooleanCircuit n) :=
  SATQueryCertificate.encode ⟨n + C.gateCount, validTraceFormula C⟩

def parityCode {n : Nat} (C : BooleanCircuit n) :=
  BinaryResidue.encodeParityCircuit ⟨n + C.gateCount, BooleanCircuit.ofFormula (validTraceFormula C)⟩

end NPOracle.BitEmit
