import Theoretical.Source.EncodedSourceIOPins
import Theoretical.Source.SourceProgramSerializationRecordExpr
import Theoretical.Source.SourceProgramSerializationRecordPadding

set_option backward.isDefEq.respectTransparency false

/-!
# An executed serializer for internally pinned source code

The input is the ordinary one-hot serialization of a typed `(n+2)`-input
program. A concrete finite NAND circuit reads those bits and writes the exact
serialization of the `n`-input closed program. Both the generated program and
the serializer synthesize their own constant wires. No serialization oracle or
enumeration of descriptor assignments is used.
-/
namespace NuSeal.EncodedSourceIOPins
open Compiler NandArithmetic UniversalNand SourceProgramSerialization

/-- Constructing the typed DAG preserves its chronological raw gate addresses. -/
theorem codeProgram_edges {n t : Nat} (c : Code n t) :
    edges c.program = codeEdges c := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Code.program, edges, ih]
      unfold codeEdges
      rw [List.ofFn_succ']
      simp only [Code.prefix, List.concat_eq_append]

/-- A descriptor's fields become record fields by direct input-wire selection.
Only the public size field is constant. -/
def descriptorRecordExpr (n t : Nat) : RecordExpr (descriptionBits n t+2) n 1 t where
  size i := boolExpr (decide (i.val = t))
  edge side j wire := .var ((if side then rightSlot j wire else leftSlot j wire).castAdd 2)
  output _ wire := .var ((outputSlot wire).castAdd 2)

theorem descriptorRecordExpr_eval {n t : Nat} (c : Code n t) :
    (descriptorRecordExpr n t).eval (KESelectorCircuit.pinned c.serialize.bits) =
      encodeCircuit (codeCircuit c) t := by
  apply SyntaxRecord.ext
  · funext i
    simp [RecordExpr.eval, descriptorRecordExpr, encodeCircuit]
  · funext side j wire
    cases side <;>
      simp [RecordExpr.eval, descriptorRecordExpr, Expr.eval,
        KESelectorCircuit.pinned_left, encodeCircuit, codeCircuit,
        codeProgram_edges, rawEdgeSelect_code_left, rawEdgeSelect_code_right]
  · funext o wire
    simp [RecordExpr.eval, descriptorRecordExpr, Expr.eval,
      KESelectorCircuit.pinned_left, encodeCircuit, codeCircuit,
      Code.serialize, oneHot, Fin.ext_iff]

theorem descriptorRecordExpr_bounded (n t : Nat) :
    (descriptorRecordExpr n t).Bounded 0 := by
  simp [RecordExpr.Bounded, descriptorRecordExpr, Expr.cost]

/-- Compose the literal three-gate pin circuit with the dynamically read code. -/
def closedRecordExpr {n : Nat} (seed : Fin n) (t : Nat) :
    RecordExpr (descriptionBits (n+2) t+2) n 1 (3+t) :=
  composeExpr (RecordExpr.constant (encodeCircuit (pinInput seed) 3))
    (descriptorRecordExpr (n+2) t)

theorem closedRecordExpr_eval {n t : Nat} (seed : Fin n) (c : Code (n+2) t) :
    (closedRecordExpr seed t).eval (KESelectorCircuit.pinned c.serialize.bits) =
      encodeCircuit (closedCircuit seed c) (3+t) := by
  rw [closedRecordExpr, composeExpr_eval, RecordExpr.eval_constant, descriptorRecordExpr_eval]
  exact composeRecord_encode (pinInput seed) (codeCircuit c) 3 t
    (by simp) (by simp)

theorem closedRecordExpr_bounded {n : Nat} (seed : Fin n) (t : Nat) :
    (closedRecordExpr seed t).Bounded (composeCost (n+2) 3 t 0 0) :=
  composeExpr_bounded _ _ (RecordExpr.constant_bounded _) (descriptorRecordExpr_bounded _ _)

/-- A descriptor has an output selector even when its gate capacity is zero. -/
def descriptorSeed (n t : Nat) : Fin (descriptionBits (n+2) t) :=
  ⟨0, by rw [descriptionBits_polynomial]; positivity⟩

/-- Actual NAND preprocessing from one ordinary bit string to another. -/
def generator {n : Nat} (seed : Fin n) (t : Nat) :
    Circuit (descriptionBits (n+2) t) (descriptionBits n (3+t)) :=
  ((closedRecordExpr seed t).compile (descriptorSeed n t)).comp
    (paddingGenerator n (3+t) (3+t))

/-- The output is the literal serialization of `closedCode`, including its
existing typed-code padding/cast convention, not merely an equivalent program. -/
theorem generator_eval {n t : Nat} (seed : Fin n) (c : Code (n+2) t) :
    (generator seed t).eval c.serialize.bits = (closedCode seed c).serialize.bits := by
  rw [generator, Circuit.eval_comp, RecordExpr.compile_eval, closedRecordExpr_eval]
  simpa only [closedCode] using
    paddingGenerator_encode (closedCircuit seed c) (3+t) (3+t) (by simp) (by simp)

/-- A fully numerical polynomial in ordinary input arity and original capacity. -/
def generatorGateBound (n t : Nat) : Nat :=
  6 + (t+4+(2*t+7)*(n+t+3)) * (20*t^2+20*n*t+100*t+20*n+123) +
    (2*t+7)*(n+t+3)*(5*t+25)

theorem generator_gates_le {n : Nat} (seed : Fin n) (t : Nat) :
    (generator seed t).gates ≤ generatorGateBound n t := by
  rw [generator, Circuit.gates_comp]
  calc
    _ ≤ (3 + recordLength n 1 (3+t) * composeCost (n+2) 3 t 0 0) +
        (3 + (2*(3+t)+1)*(n+(3+t))*(5*(3+t)+10)) :=
      Nat.add_le_add
        (RecordExpr.compile_gates_le _ _ _ (closedRecordExpr_bounded seed t))
        (paddingGenerator_gates_le_polynomial n (3+t) (3+t))
    _ = generatorGateBound n t := by
      unfold generatorGateBound recordLength composeCost compSizeCost compEdgeCost compOutputCost
      ring

#print axioms codeProgram_edges
#print axioms descriptorRecordExpr
#print axioms descriptorRecordExpr_eval
#print axioms descriptorRecordExpr_bounded
#print axioms closedRecordExpr
#print axioms closedRecordExpr_eval
#print axioms closedRecordExpr_bounded
#print axioms descriptorSeed
#print axioms generator
#print axioms generator_eval
#print axioms generatorGateBound
#print axioms generator_gates_le

end NuSeal.EncodedSourceIOPins
