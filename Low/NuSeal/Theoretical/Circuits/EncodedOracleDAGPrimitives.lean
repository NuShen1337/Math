import Theoretical.Circuits.EncodedOracleDAGTrace

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Concrete single-call circuits over the fixed finite oracle signature. -/
namespace NuSeal.EncodedOracleDAG
open FiniteRealLaw KernelExecutionCore

namespace Circuit
variable {σ : Signature}

/-- A call with its own literal true enable bit, and only bit-wire arguments. -/
def oracle (op : σ.Op) : Circuit σ (σ.inputArity op) (σ.outputArity op) where
  wires := (σ.inputArity op + 1) + σ.outputArity op
  program := .oracle (.const (.inputs (σ.inputArity op)) true) op
    Fin.castSucc (Fin.last (σ.inputArity op))
  output := fun i => i.natAdd (σ.inputArity op + 1)

@[simp] theorem eval_oracle (sem : Semantics σ) (op : σ.Op) (x : Bits (σ.inputArity op)) :
    (oracle op).eval sem x = sem op x := by
  apply eq_of_expect_eq
  intro test
  simp [oracle, eval, Program.eval, expect_map, expect_bind, expect_pure]

/-- Exactly one event, with the actual input bits, on every complete path. -/
theorem execute_oracle_events (sem : Semantics σ) (op : σ.Op)
    (x : Bits (σ.inputArity op)) (s : ((oracle op).execute sem x).Space) :
    ((oracle op).execute sem x).events s = [⟨op, x⟩] := by
  change [] ++ (oracleStep sem op Fin.castSucc (Fin.last (σ.inputArity op))
    (appendBit x true)).events s.2 = _
  rw [oracleStep_events_enabled sem op Fin.castSucc (Fin.last (σ.inputArity op))
    (appendBit x true) (appendBit_new x true)]
  simp

@[simp] theorem constants_oracle (op : σ.Op) : (oracle op).program.constants = 1 := rfl
@[simp] theorem gates_oracle (op : σ.Op) : (oracle op).program.gates = 0 := rfl
@[simp] theorem calls_oracle (op : σ.Op) : (oracle op).program.calls = 1 := rfl
@[simp] theorem oracleWires_oracle (op : σ.Op) :
    (oracle op).program.oracleWires = σ.outputArity op := by simp [oracle, Program.oracleWires]
@[simp] theorem oracleCost_oracle (price : σ.Op → Nat) (op : σ.Op) :
    (oracle op).program.oracleCost price = price op := by simp [oracle, Program.oracleCost]

theorem exactCost_oracle (price : σ.Op → Nat) (op : σ.Op) (x : Bits (σ.inputArity op)) :
    (oracle op).ExactCost price x (price op) := by
  simp [ExactCost, Valid, oracle, Program.Valid]

theorem execute_oracle_traceCost (sem : Semantics σ) (price : σ.Op → Nat)
    (op : σ.Op) (x : Bits (σ.inputArity op)) (s : ((oracle op).execute sem x).Space) :
    traceCost (fun e : Event σ => price e.1) (((oracle op).execute sem x).events s) =
      price op := by rw [execute_oracle_events, traceCost_singleton]

end Circuit
end NuSeal.EncodedOracleDAG
