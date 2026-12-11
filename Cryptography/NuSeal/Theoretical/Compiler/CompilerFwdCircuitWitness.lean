import Theoretical.Compiler.CompilerFwdCircuitOriginal

set_option backward.isDefEq.respectTransparency false

/-! # One actual NAND DAG for literal CompiledPublicData.witness -/
noncomputable section
namespace NuSeal.CompilerFwdCircuit
open Compiler CompilerCompCircuit NandArithmetic SourceEncoding
open scoped BigOperators

/-- Finish in the original scalar codec's exact order, including the final guard.
The source pack indices, rather than an alternative serialization, select outputs. -/
def finishCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (workLength g N+payloadLength g N) (CompiledPublicData.length g N) :=
  Circuit.bundle (Fin.lastCases
    (Circuit.select (fun _ : Fin 1 => (one g N).castAdd (payloadLength g N)))
    (fun out : Fin (KEWitnessEncoding.payloadLength (params g N).coefficientCount (params g N).radius) =>
      let ib : Fin ((params g N).coefficientCount*1) × Fin (width g N+1) := finProdFinEquiv.symm out
      let iu : Fin (params g N).coefficientCount × Fin 1 := finProdFinEquiv.symm ib.1
      let jk := (scalarLayout (params g N)).symm iu.1
      (signedCoefficientCircuit g N jk.1 jk.2).mapOutput (fun _ : Fin 1 => ib.2)))

theorem finishCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (point : Fin a → Bool) :
    (finishCircuit g N).eval (unmixedBits g N code tape point) = commonWitness g N code tape point := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [finishCircuit, Circuit.eval_bundle, Fin.lastCases_last, Circuit.eval_select,
      Function.comp_apply, unmixedBits, unmixedCircuit_raw, evaluationBits_one,
      commonWitness, parameterWitness, KEWitnessEncoding.encode]
    simp only [params, commonProgram, Fin.lastCases_last]
  · simp only [finishCircuit, Circuit.eval_bundle, Fin.lastCases_castSucc, Circuit.eval_mapOutput,
      Function.comp_apply, signedCoefficientCircuit_eval, commonWitness, parameterWitness,
      KEWitnessEncoding.encode, SourceEncoding.encode, SourceEncoding.pack]

/-- Chosen solely by the evaluator graph and public index, before any descriptor,
public randomness, or planted point. Every operation is finite NAND syntax. -/
def witnessCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (inputLength g N) (CompiledPublicData.length g N) :=
  ((evaluationCircuit g N).comp (unmixedCircuit g N)).comp (finishCircuit g N)

/-- Literal all-input functional realization of the original compiler's witness. -/
theorem witnessCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N) (point : Fin a → Bool) :
    (witnessCircuit g N).eval (input g N code tape point) =
      CompiledPublicData.witness g N point code tape := by
  rw [witnessCircuit, Circuit.eval_comp, Circuit.eval_comp, evaluationCircuit_eval]
  change (finishCircuit g N).eval (unmixedBits g N code tape point) = _
  rw [finishCircuit_eval, commonWitness_original]

/-- Public polynomial in the actual graph/tape/codec dimensions. -/
def gateBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  3+g.program.gates + payloadLength g N*(38+8*(width g N+1)) +
    CompiledPublicData.length g N*signedCoefficientGateBound g N

theorem finishCircuit_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (finishCircuit g N).gates ≤ CompiledPublicData.length g N*signedCoefficientGateBound g N := by
  rw [finishCircuit, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _ : Fin (CompiledPublicData.length g N), signedCoefficientGateBound g N := by
      apply Finset.sum_le_sum
      intro i _
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.lastCases_castSucc, Circuit.gates_mapOutput]
        exact signedCoefficientCircuit_gates_le g N _ _
    _ = _ := by simp

theorem witnessCircuit_gates_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (witnessCircuit g N).gates ≤ gateBound g N := by
  rw [witnessCircuit, Circuit.gates_comp, Circuit.gates_comp, evaluationCircuit_gates]
  have hu := unmixedCircuit_gates_le g N
  have hf := finishCircuit_gates_le g N
  unfold gateBound
  omega

/-- Acceptance is needed for relation completeness, not for circuit execution. -/
theorem witnessCircuit_valid {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N) (point : Fin a → Bool)
    (hp : g.eval code point = true) :
    CompiledPublicData.verify g N code tape ((witnessCircuit g N).eval (input g N code tape point)) = true := by
  rw [witnessCircuit_eval]
  exact CompiledPublicData.witness_valid g N point code tape hp

theorem witnessCircuit_extract {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N) (point : Fin a → Bool)
    (hp : g.eval code point = true) :
    CompiledPublicData.extract g N code tape ((witnessCircuit g N).eval (input g N code tape point)) = point := by
  rw [witnessCircuit_eval]
  exact CompiledPublicData.extract_witness g N point code tape hp

def inputCode {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (inputLength g N) → Bool) : Fin s → Bool :=
  fun i => x ((i.castAdd ((commonProgram g).rawTapeLength N)).castAdd a)
def inputTape {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (inputLength g N) → Bool) : CompiledPublicData.Tape g N :=
  fun i => x ((i.natAdd s).castAdd a)
def inputPoint {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (inputLength g N) → Bool) : Fin a → Bool :=
  fun i => x (i.natAdd (commonInputLength g N))

theorem input_reassemble {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (inputLength g N) → Bool) :
    input g N (inputCode g N x) (inputTape g N x) (inputPoint g N x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [input, inputCode, inputTape]
  · simp [input, inputPoint]

/-- Total ordinary-input function, using the pre-existing witness definition. -/
def witnessFunction {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (inputLength g N) → Bool) : CompiledPublicData.Witness g N :=
  CompiledPublicData.witness g N (inputPoint g N x) (inputCode g N x) (inputTape g N x)

theorem witnessCircuit_eval_all {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (inputLength g N) → Bool) : (witnessCircuit g N).eval x = witnessFunction g N x := by
  have h := witnessCircuit_eval g N (inputCode g N x) (inputTape g N x) (inputPoint g N x)
  rw [input_reassemble] at h
  exact h

end NuSeal.CompilerFwdCircuit
