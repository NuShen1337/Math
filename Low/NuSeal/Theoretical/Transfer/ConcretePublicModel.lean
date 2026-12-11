import Theoretical.Recovery.CompiledSourceRecovery
import Theoretical.Compiler.CompiledPublicStatement
import Theoretical.Circuits.GarblingCircuitCompiler

/-! # Common concrete source-code and public-generation model

The obfuscated source descriptor is executed by an actual universal NAND graph.
Fresh metadata can contain the whole inner M public key; it is generated only
from the code and the newly sampled compiler tape, never from the planted point.
-/
namespace NuSeal.ConcretePublicModel
open Compiler FiniteRealLaw

/-- One fixed universal graph, sharing the interpreter's constant pins. -/
def sourceGraph (ell gateBound : Nat) :
    EvaluatorGraph (UniversalNand.descriptionBits (ell+2) gateBound) ell
      (GarblingCircuit.descriptorGraph ell gateBound).wires :=
  ⟨(GarblingCircuit.descriptorGraph ell gateBound).program,
    (GarblingCircuit.descriptorGraph ell gateBound).output 0⟩

section
-- Avoid normalizing the large graph while identifying its evaluator projection.
attribute [local irreducible] GarblingCircuit.descriptorGraph

theorem sourceGraph_eval (ell gateBound : Nat)
    (code : Fin (UniversalNand.descriptionBits (ell+2) gateBound) → Bool)
    (x : Fin ell → Bool) :
    (sourceGraph ell gateBound).eval code x =
      (UniversalNand.graph (ell+2) gateBound).eval code (GarblingCircuit.pinned x) :=
  GarblingCircuit.descriptorGraph_eval ell gateBound code x

end

theorem sourceGraph_gates_le (ell gateBound : Nat) :
    (sourceGraph ell gateBound).program.gates ≤
      gateBound*(6*(ell+2+gateBound)^2+16*(ell+2+gateBound)+5)+
        (3*(ell+2+gateBound)^2+8*(ell+2+gateBound)+4) :=
  GarblingCircuit.descriptorGraph_gates_le ell gateBound

variable {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)

abbrev Data (Extra : Type*) := CompiledPublicData.Tape g N × Extra
abbrev Public (Extra Key : Type*) := PublicSourceReduction.Public
  (CompiledPublicData.Code s) (Data g N Extra) Key (CompiledPublicData.length g N)

/-- Public metadata may depend on all Comp output, but not on the planted point. -/
noncomputable def publicData {Extra : Type*} [Fintype Extra]
    (metadata : CompiledPublicData.Code s → CompiledPublicData.Tape g N → FiniteRealLaw Extra)
    (code : CompiledPublicData.Code s) : FiniteRealLaw (Data g N Extra) :=
  (CompiledPublicData.publicData g N code).joint (metadata code)

noncomputable def verify {Extra Key : Type*} (p : Public g N Extra Key)
    (w : CompiledPublicData.Witness g N) : Bool :=
  CompiledPublicData.verify g N p.1.1 p.1.2.1 w

noncomputable def statement {Extra Key : Type*} (repeatedPayload : Nat) (p : Public g N Extra Key) :
    Fin (CompiledPublicStatement.fixedKappa g N repeatedPayload) → Bool :=
  CompiledPublicStatement.statement g N repeatedPayload p.1.1 p.1.2.1

/-- Every raw statement bit is concrete compiler data, with fixed public layout. -/
theorem statement_verify {Extra Key : Type*} (repeatedPayload : Nat)
    (p : Public g N Extra Key) (w : CompiledPublicData.Witness g N) :
    KEStatementEncoding.rawR_KE (CompiledPublicStatement.fixedLayout g N)
      (statement g N repeatedPayload p) w = verify g N p w :=
  CompiledPublicStatement.rawVerify_eq g N repeatedPayload p.1.1 p.1.2.1 w

noncomputable def extract {Extra : Type*} (code : CompiledPublicData.Code s)
    (data : Data g N Extra) (w : CompiledPublicData.Witness g N) : BinaryWord a :=
  CompiledSourceRecovery.extract g N code data.1 w

noncomputable def witness {Extra : Type*} (point : BinaryWord a) (code : CompiledPublicData.Code s)
    (data : Data g N Extra) : CompiledPublicData.Witness g N :=
  CompiledSourceRecovery.witness g N point code data.1

theorem every_answer {Extra Key : Type*} (p : Public g N Extra Key)
    (w : CompiledPublicData.Witness g N) (hw : verify g N p w = true) :
    CompiledSourceRecovery.execute g p.1.1 (extract g N p.1.1 p.1.2 w) = true :=
  CompiledSourceRecovery.every_answer g N p.1.1 p.1.2.1 w hw

end NuSeal.ConcretePublicModel
