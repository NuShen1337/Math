import Theoretical.Circuits.EncodedOracleDAGComposition
import Theoretical.Circuits.NandArithmetic

/-! All-input embedding of the existing NAND syntax; no oracle is sampled. -/
namespace NuSeal.EncodedOracleDAG
open KernelExecutionCore

namespace Program
variable {σ : Signature}

def ofNand {n w : Nat} (p : Compiler.NandProgram n w) : Program σ n w :=
  match p with
  | .inputs _ => .inputs n
  | .step prev left right => .nand (ofNand prev) left right

theorem eval_ofNand (sem : Semantics σ) {n w : Nat}
    (p : Compiler.NandProgram n w) (x : Bits n) :
    (ofNand p).eval sem x = FiniteRealLaw.pure (p.eval x) := by
  induction p with
  | inputs => rfl
  | step prev left right ih =>
      rw [ofNand, eval, ih, law_map_pure]
      congr 1

theorem execute_ofNand_events (sem : Semantics σ) {n w : Nat}
    (p : Compiler.NandProgram n w) (x : Bits n)
    (s : ((ofNand p).execute sem x).Space) :
    ((ofNand p).execute sem x).events s = [] := by
  induction p with
  | inputs => rfl
  | step prev left right ih => exact ih s

@[simp] theorem constants_ofNand {n w : Nat} (p : Compiler.NandProgram n w) :
    (ofNand (σ := σ) p).constants = 0 := by
  induction p <;> simp_all [ofNand, constants]

@[simp] theorem gates_ofNand {n w : Nat} (p : Compiler.NandProgram n w) :
    (ofNand (σ := σ) p).gates = p.gates := by
  induction p <;> simp_all [ofNand, gates, Compiler.NandProgram.gates]

@[simp] theorem calls_ofNand {n w : Nat} (p : Compiler.NandProgram n w) :
    (ofNand (σ := σ) p).calls = 0 := by
  induction p <;> simp_all [ofNand, calls]

@[simp] theorem oracleWires_ofNand {n w : Nat} (p : Compiler.NandProgram n w) :
    (ofNand (σ := σ) p).oracleWires = 0 := by
  induction p <;> simp_all [ofNand, oracleWires]

@[simp] theorem oracleCost_ofNand (price : σ.Op → Nat) {n w : Nat}
    (p : Compiler.NandProgram n w) : (ofNand p).oracleCost price = 0 := by
  induction p <;> simp_all [ofNand, oracleCost]

end Program

namespace Circuit
variable {σ : Signature} {n m : Nat}

def ofNand (c : NandArithmetic.Circuit n m) : Circuit σ n m :=
  ⟨c.wires, Program.ofNand c.program, c.output⟩

theorem eval_ofNand (sem : Semantics σ) (c : NandArithmetic.Circuit n m) (x : Bits n) :
    (ofNand c).eval sem x = FiniteRealLaw.pure (c.eval x) := by
  change ((Program.ofNand c.program).eval sem x).map (fun a i => a (c.output i)) =
    FiniteRealLaw.pure (fun i => c.program.eval x (c.output i))
  rw [Program.eval_ofNand, law_map_pure]

theorem execute_ofNand_events (sem : Semantics σ) (c : NandArithmetic.Circuit n m)
    (x : Bits n) (s : ((ofNand c).execute sem x).Space) :
    ((ofNand c).execute sem x).events s = [] :=
  Program.execute_ofNand_events sem c.program x s

end Circuit
end NuSeal.EncodedOracleDAG
