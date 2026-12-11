import Theoretical.Compiler.CompilerCompCircuitAssembleCommon

set_option backward.isDefEq.respectTransparency false

/-!
# One ordinary-input TM2 for complete scalar Comp construction

One finite control is fixed by evaluator graph g and N, before any code/tape
bits. Every initial matrix coefficient, row update, sorted sign, and scalar
basis expansion is performed by the charged NAND program. Its real output
stack, transitions and complete control serialization are all connected below.
-/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler CompilerMixing RingEncoding Turing Computability FiniteRealLaw

def compiledLiteralBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  let n := commonInputLength g N
  let h := commonCompiledGateBound g N
  n+h*(2*(n+h)+3)+(commonShape g N).outputBits*(n+h+2)+3

def compiledTimeBound {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) : Nat :=
  24*(commonInputLength g N+compiledLiteralBound g N)^2

theorem commonCompiledCircuit_literal_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    NandTM2Framing.literalSize (commonCompiledCircuit g N) ≤ compiledLiteralBound g N :=
  CompilerTagCircuit.literalSize_le_of_gates_le _ _ (commonCompiledCircuit_gates_le g N)

theorem commonCompiledCircuit_control_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header (commonInputLength g N))
      (NandTM2Framing.suffix (commonCompiledCircuit g N))).length ≤
        433*(compiledLiteralBound g N+30)^2 :=
  (NandTM2Framing.circuit_controlDescription_length_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (commonCompiledCircuit_literal_le g N) 30) 2))

theorem commonCompiledCircuit_clock_le {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    NandTM2Framing.totalClock (commonCompiledCircuit g N) ≤ compiledTimeBound g N := by
  have h := NandTM2Framing.totalClock_le (commonCompiledCircuit g N) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (commonCompiledCircuit_literal_le g N) (commonInputLength g N)) 2))

/-- The real machine is fixed by g,N; random code appears only on its ordinary input. -/
def compiledOutputsInTime {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (commonCompiledCircuit g N))
      (List.ofFn (Fin.append code tape)) (some (List.ofFn (commonOutputBits g N code tape)))
      (compiledTimeBound g N) where
  steps := NandTM2Framing.totalClock (commonCompiledCircuit g N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, commonCompiledCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (commonCompiledCircuit g N) (Fin.append code tape)).evals_in_steps
  steps_le_m := commonCompiledCircuit_clock_le g N

def compiledRunOutput {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (commonInputLength g N))
    (NandTM2Framing.suffix (commonCompiledCircuit g N))
    (NandTM2Framing.totalClock (commonCompiledCircuit g N))
    (initList (NandTM2Framing.circuitMachine (commonCompiledCircuit g N)) (List.ofFn x))).map
      (fun st => st.stk .output)

theorem compiledRunOutput_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    compiledRunOutput g N (Fin.append code tape) = some (List.ofFn (commonOutputBits g N code tape)) := by
  unfold compiledRunOutput
  rw [NandTM2Framing.circuit_run, commonCompiledCircuit_eval]
  rfl

/-- The fallback is unreachable on every ordinary input of the fixed length. -/
def compiledMachineOutput {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) : Fin (commonShape g N).outputBits → Bool :=
  ((compiledRunOutput g N x).bind (NandTM2.vectorDecode (commonShape g N).outputBits)).getD
    (fun _ => false)

theorem compiledMachineOutput_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    compiledMachineOutput g N (Fin.append code tape) = commonOutputBits g N code tape := by
  unfold compiledMachineOutput
  rw [compiledRunOutput_eq]
  change (NandTM2.vectorDecode _ (List.ofFn (commonOutputBits g N code tape))).getD _ = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

/-- Exact scalar words are observed from the actual TM2 run. -/
theorem compiledMachineOutput_value {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (i : Fin (commonShape g N).rows) (k : Fin 256)
    (j : Fin ((commonShape g N).scalarColumns+1)) :
    wordValue (fun b => compiledMachineOutput g N (Fin.append code tape)
      (finProdFinEquiv (field (commonShape g N) i k j,b))) =
      scalarValue (commonShape g N) (commonMixed g N code tape) i k j := by
  rw [compiledMachineOutput_eq, ← commonCompiledCircuit_eval]
  exact commonCompiledCircuit_value g N code tape i k j

/-- Joint code/tape randomness is preserved by the real common machine. -/
theorem compiledMachineOutput_jointLaw {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (μ : FiniteRealLaw ((Fin s → Bool) × (Fin ((commonProgram g).rawTapeLength N) → Bool))) :
    μ.map (fun z => compiledMachineOutput g N (Fin.append z.1 z.2)) =
      μ.map (fun z => commonOutputBits g N z.1 z.2) := by
  congr 1
  funext z
  exact compiledMachineOutput_eq g N z.1 z.2

/-- Parse code and tape by fixed wire projections, with no content-dependent framing. -/
def compiledFunction {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (commonInputLength g N) → Bool) : Fin (commonShape g N).outputBits → Bool :=
  commonOutputBits g N (fun i => x (i.castAdd ((commonProgram g).rawTapeLength N)))
    (fun j => x (j.natAdd s))

theorem compiledFunction_eq_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    compiledFunction g N = (commonCompiledCircuit g N).eval := by
  funext x
  have hi : Fin.append (fun i : Fin s => x (i.castAdd ((commonProgram g).rawTapeLength N)))
      (fun j : Fin ((commonProgram g).rawTapeLength N) => x (j.natAdd s)) = x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
  have he := commonCompiledCircuit_eval g N
    (fun i => x (i.castAdd ((commonProgram g).rawTapeLength N))) (fun j => x (j.natAdd s))
  rw [hi] at he
  exact he.symm

/-- Standard mathlib ordinary-vector polytime, with public compiled costs above. -/
def compiledComputableInPolyTime {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (commonInputLength g N)).encode
      (NandTM2.vectorEncoding (commonShape g N).outputBits).encode (compiledFunction g N) := by
  rw [compiledFunction_eq_eval]
  exact NandTM2Framing.computableInPolyTime (commonCompiledCircuit g N)

end NuSeal.CompilerCompAssembly
