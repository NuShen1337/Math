import Theoretical.Source.SourceProgramSerializationTemplateGeneratorWiring
import Theoretical.Source.SourceProgramSerializationRecordExpr

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# One fixed NAND generator for a data-controlled syntax template

The generator is built from the public template before receiving descriptor
bits. Every child record is computed once and retained by NAND-DAG composition.
The result is the literal original graph's record, not an equivalent circuit.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand GeneratorWiring

namespace Template

/-- A fixed ordinary-bit circuit emitting the interpreted template's syntax. -/
def generator {data : Nat} (seed : Fin data) :
    {n k : Nat} → (t : Template data n k) → Circuit data (recordLength n k t.capacity)
  | _, _, .fixed c => (RecordExpr.constant (input := data+2) (encodeCircuit c c.gates)).compile seed
  | n, k, .choose test yes no =>
      (test.fanout ((generator seed yes).fanout (generator seed no))).comp
        ((chooseExpr (condition n k yes.capacity no.capacity)
          (yesVars n k yes.capacity no.capacity) (noVars n k yes.capacity no.capacity)).compile
          ((0 : Fin 1).castAdd (recordLength n k yes.capacity + recordLength n k no.capacity)))
  | n, r, .comp (k := k) a b =>
      ((generator seed a).fanout (generator seed b)).comp
        ((composeExpr (leftVars n k a.capacity (recordLength k r b.capacity))
          (rightVars (recordLength n k a.capacity) k r b.capacity)).compile
          ((recordSeed n k a.capacity).castAdd (recordLength k r b.capacity)))
  | n, _, .fanout (k := k) (r := r) a b =>
      ((generator seed a).fanout (generator seed b)).comp
        ((fanoutExpr (leftVars n k a.capacity (recordLength n r b.capacity))
          (rightVars (recordLength n k a.capacity) n r b.capacity)).compile
          ((recordSeed n k a.capacity).castAdd (recordLength n r b.capacity)))
  | _, k, .relabel (n := n) a f =>
      (generator seed a).comp
        ((relabelExpr (unaryVars n k a.capacity) f).compile (recordSeed n k a.capacity))
  | n, _, .mapOutput (k := k) a f =>
      (generator seed a).comp
        ((mapOutputExpr (unaryVars n k a.capacity) f).compile (recordSeed n k a.capacity))

/-- Correctness is literal graph serialization for every ordinary descriptor word. -/
theorem generator_eval {data n k : Nat} (seed : Fin data) (t : Template data n k)
    (x : Fin data → Bool) :
    (t.generator seed).eval x = (encodeCircuit (t.evalTemplate x) t.capacity).bits := by
  induction t with
  | fixed c =>
      simp only [generator, RecordExpr.compile_eval, RecordExpr.eval_constant, evalTemplate, capacity]
  | choose test yes no hy hn =>
      simp only [generator, Circuit.eval_comp, Circuit.eval_fanout, hy, hn,
        RecordExpr.compile_eval, chooseExpr_eval, condition_eval, yesVars_eval, noVars_eval]
      rw [chooseRecord_encode _ _ _ _ _ (yes.evalTemplate_gates_le x) (no.evalTemplate_gates_le x)]
      rfl
  | comp a b ha hb =>
      simp only [generator, Circuit.eval_comp, Circuit.eval_fanout, ha, hb,
        RecordExpr.compile_eval, composeExpr_eval, leftVars_eval, rightVars_eval]
      rw [composeRecord_encode _ _ _ _ (a.evalTemplate_gates_le x) (b.evalTemplate_gates_le x)]
      rfl
  | fanout a b ha hb =>
      simp only [generator, Circuit.eval_comp, Circuit.eval_fanout, ha, hb,
        RecordExpr.compile_eval, fanoutExpr_eval, leftVars_eval, rightVars_eval]
      rw [fanoutRecord_encode _ _ _ _ (a.evalTemplate_gates_le x) (b.evalTemplate_gates_le x)]
      rfl
  | relabel a f ha =>
      simp only [generator, Circuit.eval_comp, ha, RecordExpr.compile_eval,
        relabelExpr_eval, unaryVars_eval]
      rw [relabelRecord_encode _ _ (a.evalTemplate_gates_le x)]
      rfl
  | mapOutput a f ha =>
      simp only [generator, Circuit.eval_comp, ha, RecordExpr.compile_eval,
        mapOutputExpr_eval, unaryVars_eval, mapOutputRecord_encode]
      rfl

end Template
end NuSeal.SourceProgramSerialization
