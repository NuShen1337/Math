import Theoretical.Compiler.CompilerCompCircuitAssembleStatement

set_option backward.isDefEq.respectTransparency false

/-!
# Actual ordinary-input TM2 for the original fully padded public statement

The same machine, fixed by g, N and public padding capacity, returns the literal
CompiledPublicStatement.statement for every descriptor and original raw tape.
No matrix, target, header, field encoding or padding is provided for free.
-/
noncomputable section
namespace NuSeal.CompilerCompAssembly
open CompilerCompCircuit NandArithmetic Compiler Turing Computability FiniteRealLaw

def statementLiteralBound {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) : Nat :=
  let n := commonInputLength g N
  let h := statementGateBound g N
  n+h*(2*(n+h)+3)+(CompiledPublicStatement.fixedKappa g N repeatedPayload)*(n+h+2)+3

def statementTimeBound {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) : Nat :=
  24*(commonInputLength g N+statementLiteralBound g N repeatedPayload)^2

theorem statementCircuit_literal_le {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    NandTM2Framing.literalSize (statementCircuit g N repeatedPayload) ≤
      statementLiteralBound g N repeatedPayload :=
  CompilerTagCircuit.literalSize_le_of_gates_le _ _ (statementCircuit_gates_le g N repeatedPayload)

theorem statementCircuit_control_le {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header (commonInputLength g N))
      (NandTM2Framing.suffix (statementCircuit g N repeatedPayload))).length ≤
        433*(statementLiteralBound g N repeatedPayload+30)^2 :=
  (NandTM2Framing.circuit_controlDescription_length_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (statementCircuit_literal_le g N repeatedPayload) 30) 2))

theorem statementCircuit_clock_le {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    NandTM2Framing.totalClock (statementCircuit g N repeatedPayload) ≤
      statementTimeBound g N repeatedPayload := by
  have h := NandTM2Framing.totalClock_le (statementCircuit g N repeatedPayload) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (statementCircuit_literal_le g N repeatedPayload) (commonInputLength g N)) 2))

/-- A real run from ordinary code/tape bits returns every original padded ξ bit. -/
def statementOutputsInTime {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (statementCircuit g N repeatedPayload))
      (List.ofFn (Fin.append code tape))
      (some (List.ofFn (CompiledPublicStatement.statement g N repeatedPayload code tape)))
      (statementTimeBound g N repeatedPayload) where
  steps := NandTM2Framing.totalClock (statementCircuit g N repeatedPayload)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, statementCircuit_eval] using
      (NandTM2Framing.outputsInExactTime
        (statementCircuit g N repeatedPayload) (Fin.append code tape)).evals_in_steps
  steps_le_m := statementCircuit_clock_le g N repeatedPayload

/-- Keep the machine and dimensions abstract while observing its halted output. -/
theorem circuitRunOutput_eval {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    (NandTM2Framing.run (NandTM2Framing.header n) (NandTM2Framing.suffix c)
      (NandTM2Framing.totalClock c)
      (initList (NandTM2Framing.circuitMachine c) (List.ofFn x))).map
        (fun st => st.stk .output) = some (List.ofFn (c.eval x)) := by
  rw [NandTM2Framing.circuit_run]
  rfl

def statementRunOutput {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (x : Fin (commonInputLength g N) → Bool) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (commonInputLength g N))
    (NandTM2Framing.suffix (statementCircuit g N repeatedPayload))
    (NandTM2Framing.totalClock (statementCircuit g N repeatedPayload))
    (initList (NandTM2Framing.circuitMachine (statementCircuit g N repeatedPayload)) (List.ofFn x))).map
      (fun st => st.stk .output)

theorem statementRunOutput_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    statementRunOutput g N repeatedPayload (Fin.append code tape) =
      some (List.ofFn (CompiledPublicStatement.statement g N repeatedPayload code tape)) := by
  have h := circuitRunOutput_eval (statementCircuit g N repeatedPayload) (Fin.append code tape)
  rw [statementCircuit_eval] at h
  exact h

theorem vectorDecodedOutput_of_eq {k : Nat} (out : Option (List Bool))
    (y : Fin k → Bool) (h : out = some (List.ofFn y)) :
    (out.bind (NandTM2.vectorDecode k)).getD (fun _ => false) = y := by
  simp only [h, Option.bind_some, NandTM2.vectorDecode_ofFn, Option.getD_some]

/-- This observer reads the genuine TM2 output; its default branch is unreachable. -/
def statementMachineOutput {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (x : Fin (commonInputLength g N) → Bool) : Fin (CompiledPublicStatement.fixedKappa g N repeatedPayload) → Bool :=
  ((statementRunOutput g N repeatedPayload x).bind
    (NandTM2.vectorDecode (CompiledPublicStatement.fixedKappa g N repeatedPayload))).getD (fun _ => false)

theorem statementMachineOutput_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    statementMachineOutput g N repeatedPayload (Fin.append code tape) =
      CompiledPublicStatement.statement g N repeatedPayload code tape := by
  exact vectorDecodedOutput_of_eq _ _ (statementRunOutput_eq g N repeatedPayload code tape)

/-- Exact original Comp law for arbitrary, potentially correlated descriptor/tape draws. -/
theorem statementMachineOutput_jointLaw {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (μ : FiniteRealLaw ((Fin s → Bool) × (Fin ((commonProgram g).rawTapeLength N) → Bool))) :
    μ.map (fun z => statementMachineOutput g N repeatedPayload (Fin.append z.1 z.2)) =
      μ.map (fun z => CompiledPublicStatement.statement g N repeatedPayload z.1 z.2) := by
  congr 1
  funext z
  exact statementMachineOutput_eq g N repeatedPayload z.1 z.2

/-- All canonicality/header/capacity/padding checks pass on the actual machine output. -/
theorem statementMachineOutput_valid {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool) :
    KEStatementEncoding.valid (CompiledPublicStatement.fixedLayout g N)
      (statementMachineOutput g N repeatedPayload (Fin.append code tape)) = true := by
  rw [statementMachineOutput_eq]
  exact CompiledPublicStatement.statement_valid g N repeatedPayload code tape

/-- Raw KE receives the physically constructed statement on every Boolean witness. -/
theorem statementMachineOutput_rawR_KE {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (code : Fin s → Bool) (tape : Fin ((commonProgram g).rawTapeLength N) → Bool)
    (ω : CompiledPublicData.Witness g N) :
    KEStatementEncoding.rawR_KE (CompiledPublicStatement.fixedLayout g N)
      (statementMachineOutput g N repeatedPayload (Fin.append code tape)) ω =
        CompiledPublicData.verify g N code tape ω := by
  rw [statementMachineOutput_eq]
  exact CompiledPublicStatement.rawVerify_eq g N repeatedPayload code tape ω

def statementFunction {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)
    (x : Fin (commonInputLength g N) → Bool) : Fin (CompiledPublicStatement.fixedKappa g N repeatedPayload) → Bool :=
  CompiledPublicStatement.statement g N repeatedPayload
    (fun i => x (i.castAdd ((commonProgram g).rawTapeLength N))) (fun j => x (j.natAdd s))

theorem statementFunction_eq_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    statementFunction g N repeatedPayload = (statementCircuit g N repeatedPayload).eval := by
  funext x
  have hi : Fin.append (fun i : Fin s => x (i.castAdd ((commonProgram g).rawTapeLength N)))
      (fun j : Fin ((commonProgram g).rawTapeLength N) => x (j.natAdd s)) = x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
  have he := statementCircuit_eval g N repeatedPayload
    (fun i => x (i.castAdd ((commonProgram g).rawTapeLength N))) (fun j => x (j.natAdd s))
  rw [hi] at he
  exact he.symm

/-- Standard ordinary-vector TM2 polytime for the exact original padded statement. -/
def statementComputableInPolyTime {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (commonInputLength g N)).encode
      (NandTM2.vectorEncoding (CompiledPublicStatement.fixedKappa g N repeatedPayload)).encode
      (statementFunction g N repeatedPayload) := by
  rw [statementFunction_eq_eval]
  exact NandTM2Framing.computableInPolyTime (statementCircuit g N repeatedPayload)

end NuSeal.CompilerCompAssembly
