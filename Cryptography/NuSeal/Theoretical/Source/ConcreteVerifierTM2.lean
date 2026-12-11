import Theoretical.Circuits.NandTM2Computable
import Theoretical.Circuits.KESelectorCircuitRelation
import Theoretical.Source.SourceCircuitCompiler

set_option backward.isDefEq.respectTransparency false

/-! # The original verifier leaves on a genuine finite-alphabet TM2

These certificates include reading the encoded program and raw input, all wire
scans, and canonical stack cleanup. They no longer assume a structured-list
machine simulation. Constructing the circuit/descriptor bytes, other wrapper
operations, quantum primitive realization, and whole-test admission remain
separate. Hostile statement/witness bits are data, not untrusted machine code.
-/
namespace NuSeal.ConcreteVerifierTM2
open NandArithmetic KEStatementEncoding

/-- The actual circuit evaluator has a constructed standard polynomial-time
implementation; program bytes are part of the charged input encoding. -/
theorem circuit_polytime {n k : Nat} (c : Circuit n k) :
    Nonempty (Turing.TM2ComputableInPolyTime (NandTM2.inputEncoding c).encode
      (NandTM2.vectorEncoding k).encode c.eval) := ⟨NandTM2.computableInPolyTime c⟩

/-- All raw relation-verifier inputs, including invalid encodings, are covered
by actual timed TM2 execution with canonical output and cleared auxiliaries. -/
theorem raw_relation_timed_correct (p : Layout) (κ : Nat) (bits : StatementBits κ)
    (w : KEWitnessEncoding.Witness p.coefficients p.radius) :
    Nonempty (Turing.TM2OutputsInTime NandTM2.machine
      (NandTM2.encodeInput (KERelationCircuit.relationCircuit p κ) (KERelationCircuit.rawInputs p bits w))
      (some [rawR_KE p bits w])
      (18 * (NandTM2.encodeInput (KERelationCircuit.relationCircuit p κ)
        (KERelationCircuit.rawInputs p bits w)).length^2)) := by
  have h := NandTM2.outputsInTime (KERelationCircuit.relationCircuit p κ)
    (KERelationCircuit.rawInputs p bits w)
  exact ⟨by simpa [List.ofFn_succ, KERelationCircuit.relationCircuit_eval] using h⟩

/-- One shared actual C_KE graph, on every baseline and every full probe. -/
theorem common_ke_timed_correct (p : Layout) (κ : Nat)
    (x : KESelectorCircuit.Bits (KESelectorCircuit.inputs κ (KESelectorCircuit.witnessLength p))) :
    Nonempty (Turing.TM2OutputsInTime NandTM2.machine
      (NandTM2.encodeInput (KESelectorCircuit.C_KE p κ) x)
      (some (List.ofFn (KESelectorCircuit.encodeOutput (KE.totalKEFunction (rawR_KE p) x))))
      (18 * (NandTM2.encodeInput (KESelectorCircuit.C_KE p κ) x).length^2)) := by
  exact ⟨by simpa only [KESelectorCircuit.C_KE_eval] using
    NandTM2.outputsInTime (KESelectorCircuit.C_KE p κ) x⟩

section
attribute [local irreducible] SourceCircuitCompiler.commonCircuit

/-- The original source checker executes with matrix/threshold descriptor and
raw candidate as data; its fixed machine graph is independent of those values. -/
theorem original_source_timed_correct {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (u : BinaryWord (SourceEncoding.bitLength r d B)) :
    let c := SourceCircuitCompiler.commonCircuit r d t B
    let input := Compiler.evaluatorInputs (SourceCircuitCompiler.description (d := d) B F S)
      (fun i => SourceEncoding.bitToBool (u i))
    Nonempty (Turing.TM2OutputsInTime NandTM2.machine (NandTM2.encodeInput c input)
      (some [SourceEncoding.sourceVerifier B F S u])
      (18 * (NandTM2.encodeInput c input).length^2)) := by
  dsimp only
  have he : (SourceCircuitCompiler.commonCircuit r d t B).eval
      (Compiler.evaluatorInputs (SourceCircuitCompiler.description (d := d) B F S)
        (fun i => SourceEncoding.bitToBool (u i))) 0 = SourceEncoding.sourceVerifier B F S u :=
    SourceCircuitCompiler.commonGraph_eval_binaryWord B F S hS u
  have h := NandTM2.outputsInTime (SourceCircuitCompiler.commonCircuit r d t B)
    (Compiler.evaluatorInputs (SourceCircuitCompiler.description (d := d) B F S)
      (fun i => SourceEncoding.bitToBool (u i)))
  exact ⟨by simpa only [List.ofFn_succ, List.ofFn_zero, he] using h⟩

end
end NuSeal.ConcreteVerifierTM2
