import Theoretical.Compiler.CompilerCompTM2GraphResources
import Theoretical.Circuits.ConcreteFramedVerifierTM2

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Global graph/payload polynomial resource bounds for actual Comp

These bounds eliminate every generated modulus/dimension/word-size quantity.
They depend only on N, evaluator wires and gates, descriptor length, and public
repeated-payload length. Output/address/control costs include the complete κ
format, including headers and physically written zero padding.
-/
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler

def cellsEnvelope (B : Nat) : Nat := B*((columnEnvelope B+1)*256)
def stateBitsEnvelope (B : Nat) : Nat := cellsEnvelope B*(wordEnvelope B+1)
def scalarBitsEnvelope (B : Nat) : Nat := (B*256)*(columnEnvelope B*256+1)*(wordEnvelope B+1)

def gateEnvelope (B : Nat) : Nat :=
  6+constructionGateBound (cellsEnvelope B) (wordEnvelope B) (wordEnvelope B) B+
    stateBitsEnvelope B*signedForwardGateBound (columnEnvelope B) (tagEnvelope B) (wordEnvelope B)+
    scalarBitsEnvelope B*expansionGateBound (wordEnvelope B) 256

theorem constructionGateBound_mono {k k' w w' r r' u u' : Nat}
    (hk : k ≤ k') (hw : w ≤ w') (hr : r ≤ r') (hu : u ≤ u') :
    constructionGateBound k w r u ≤ constructionGateBound k' w' r' u' := by
  unfold constructionGateBound initialGateBound affineGateBound
  gcongr

theorem signedForwardGateBound_mono {n n' t t' w w' : Nat}
    (hn : n ≤ n') (ht : t ≤ t') (hw : w ≤ w') :
    signedForwardGateBound n t w ≤ signedForwardGateBound n' t' w' := by
  unfold signedForwardGateBound forwardGateBound CompilerTagCircuit.gateBound
  gcongr

theorem expansionGateBound_mono {w w' : Nat} (hw : w ≤ w') (d : Nat) :
    expansionGateBound w d ≤ expansionGateBound w' d := by
  unfold expansionGateBound expansionWidth
  gcongr

theorem common_shape_envelopes {s a m : Nat} (g : EvaluatorGraph s a m) (N B : Nat)
    (hn : ((commonProgram g).compilerParameters N).n ≤ B) :
    commonCells g N ≤ cellsEnvelope B ∧
    (commonShape g N).stateBits ≤ stateBitsEnvelope B ∧
    (commonShape g N).outputBits ≤ scalarBitsEnvelope B := by
  rcases parameter_envelopes ((commonProgram g).compilerParameters N) B hn with ⟨hk,hc,hq,hr,hw,ht,hi,hf⟩
  have hcells : commonCells g N ≤ cellsEnvelope B := by
    unfold commonCells commonPayload cellsEnvelope
    gcongr
    exact Nat.add_le_add_right hc 1
  refine ⟨hcells,?_,?_⟩
  · change commonCells g N*((commonProgram g).wordWidth N+1) ≤ _
    exact Nat.mul_le_mul hcells (Nat.add_le_add_right hw 1)
  · unfold Shape.outputBits Shape.fields Shape.scalarRows Shape.scalarColumns commonShape scalarBitsEnvelope
    dsimp
    gcongr
    exact hw

theorem common_statementGateBound_le_envelope {s a m : Nat} (g : EvaluatorGraph s a m) (N B : Nat)
    (hn : ((commonProgram g).compilerParameters N).n ≤ B) : statementGateBound g N ≤ gateEnvelope B := by
  rcases parameter_envelopes ((commonProgram g).compilerParameters N) B hn with ⟨hk,hc,hq,hr,hw,ht,hi,hf⟩
  rcases common_shape_envelopes g N B hn with ⟨hcell,hstate,hscalar⟩
  have hw' : (commonProgram g).wordWidth N ≤ wordEnvelope B := hw
  have hconstruct := constructionGateBound_mono hcell hw' hw' hk
  have hsort := signedForwardGateBound_mono hc ht hw
  have hexpand := expansionGateBound_mono hw 256
  have hsorted : (commonShape g N).stateBits*
      signedForwardGateBound (commonShape g N).columns (commonShape g N).tagWidth (commonShape g N).w ≤
      stateBitsEnvelope B*signedForwardGateBound (columnEnvelope B) (tagEnvelope B) (wordEnvelope B) :=
    Nat.mul_le_mul hstate hsort
  have hscalar' : (commonShape g N).outputBits*expansionGateBound (commonShape g N).w 256 ≤
      scalarBitsEnvelope B*expansionGateBound (wordEnvelope B) 256 := Nat.mul_le_mul hscalar hexpand
  unfold statementGateBound commonCompiledGateBound finalGateBound gateEnvelope
  omega

/-- Explicit public graph-size bound, containing no generated prime/order values. -/
def graphGateBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  gateEnvelope (commonGraphScale g N)

def graphInputBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  s+tapeEnvelope (commonGraphScale g N)

def graphKappaBound {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) : Nat :=
  kappaEnvelope (commonGraphScale g N) repeatedPayload

def graphLiteralBound {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) : Nat :=
  let n := graphInputBound g N
  let h := graphGateBound g N
  n+h*(2*(n+h)+3)+graphKappaBound g N repeatedPayload*(n+h+2)+3

def graphTimeBound {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) : Nat :=
  24*(graphInputBound g N+graphLiteralBound g N repeatedPayload)^2

def graphControlBound {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) : Nat :=
  433*(graphLiteralBound g N repeatedPayload+30)^2

theorem statementCircuit_gates_le_graph {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    (statementCircuit g N repeatedPayload).gates ≤ graphGateBound g N :=
  (statementCircuit_gates_le g N repeatedPayload).trans
    (common_statementGateBound_le_envelope g N _ (common_n_le_graphScale g N))

theorem statementLiteralBound_le_graph {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    statementLiteralBound g N repeatedPayload ≤ graphLiteralBound g N repeatedPayload := by
  have hi := common_input_le_envelope g N
  have hg := common_statementGateBound_le_envelope g N _ (common_n_le_graphScale g N)
  have hk := common_kappa_le_envelope g N repeatedPayload
  dsimp only [statementLiteralBound, graphLiteralBound, graphInputBound, graphGateBound, graphKappaBound]
  gcongr

theorem statementCircuit_literal_le_graph {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    NandTM2Framing.literalSize (statementCircuit g N repeatedPayload) ≤ graphLiteralBound g N repeatedPayload :=
  (statementCircuit_literal_le g N repeatedPayload).trans (statementLiteralBound_le_graph g N repeatedPayload)

/-- Complete finite control, not merely the count of labels or NAND gates. -/
theorem statementCircuit_control_le_graph {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header (commonInputLength g N))
      (NandTM2Framing.suffix (statementCircuit g N repeatedPayload))).length ≤
        graphControlBound g N repeatedPayload :=
  (statementCircuit_control_le g N repeatedPayload).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (statementLiteralBound_le_graph g N repeatedPayload) 30) 2))

/-- Actual ordinary-input runtime bounded only by supplied graph/payload sizes. -/
theorem statementCircuit_clock_le_graph {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    NandTM2Framing.totalClock (statementCircuit g N repeatedPayload) ≤ graphTimeBound g N repeatedPayload := by
  apply (statementCircuit_clock_le g N repeatedPayload).trans
  exact Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left
    (Nat.add_le_add (common_input_le_envelope g N) (statementLiteralBound_le_graph g N repeatedPayload)) 2)

/-- Start-label name and complete transition table are charged together. -/
def graphFullControlBound {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) : Nat :=
  434*(graphLiteralBound g N repeatedPayload+30)^2

theorem statementCircuit_fullControl_le_graph {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    (ConcreteFramedVerifierTM2.controlBits (statementCircuit g N repeatedPayload)).length ≤
      graphFullControlBound g N repeatedPayload :=
  (ConcreteFramedVerifierTM2.controlBits_bound _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (statementCircuit_literal_le_graph g N repeatedPayload) 30) 2))

/-- The exact original padded-statement run with a graph/payload-only clock. -/
noncomputable def statementOutputsInGraphTime {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (statementCircuit g N repeatedPayload))
      (List.ofFn (Fin.append code tape))
      (some (List.ofFn (CompiledPublicStatement.statement g N repeatedPayload code tape)))
      (graphTimeBound g N repeatedPayload) where
  steps := NandTM2Framing.totalClock (statementCircuit g N repeatedPayload)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, statementCircuit_eval] using
      (NandTM2Framing.outputsInExactTime
        (statementCircuit g N repeatedPayload) (Fin.append code tape)).evals_in_steps
  steps_le_m := statementCircuit_clock_le_graph g N repeatedPayload

end NuSeal.CompilerCompAssembly
