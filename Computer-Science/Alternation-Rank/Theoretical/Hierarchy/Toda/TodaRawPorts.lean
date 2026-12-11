import Theoretical.Hierarchy.Advice.RawParityWitnessVerifierTM
import Theoretical.Hierarchy.Toda.TodaPortCompose
import Theoretical.Machines.BitOracle.BitMachineClean

namespace NPOracle.TodaExistential.Timed.RawPorts

open Turing Polynomial RawParityWitnessVerifierTM BinaryResidue

def port : Fin 4 → Stack
  | 0 => .prepare .word
  | 1 => .prepare .witness
  | 2 => .prepare .reversed
  | _ => .evaluate .results

def bank (w a b c : List Bool) : (k : Stack) → List (Alphabet k)
  | .prepare .word => w
  | .prepare .witness => a
  | .prepare .reversed => b
  | .evaluate .results => c
  | _ => []

def verifier : ThreeBlockTime.Verifier where
  tm := machine
  port := port
  distinct := by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | cases h
  binary i := by fin_cases i <;> rfl
  output := rfl
  load := bank
  reads := by intro w a b c i; fin_cases i <;> rfl
  blank := by
    intro w a b c k h
    rcases k with k|k
    · cases k <;> first | rfl | exact False.elim (h ⟨0,rfl⟩) | exact False.elim (h ⟨1,rfl⟩) |
        exact False.elim (h ⟨2,rfl⟩)
    · cases k <;> first | rfl | exact False.elim (h ⟨3,rfl⟩)

noncomputable def clock : Polynomial Nat := 32 * (2 * X + 1)^2 + 5*X + 8

theorem evaluate (w : List Bool) (x : Transcript w.length) :
    verifier.runs clock w (List.ofFn x) [] [] (rawParityWitness w x) := by
  obtain ⟨d,halt,out,run⟩ := run_raw_parity_witness w x
  have eq : start w (List.ofFn x) =
      ⟨some machine.main,machine.initialState,bank w (List.ofFn x) [] []⟩ := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    funext k
    rcases k with k|k <;> cases k <;> rfl
  have size : timeBound w.length = clock.eval w.length := by
    simp only [clock,timeBound,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one,eval_X]
  rw [eq,size] at run
  exact ⟨d,run,halt,out⟩

end NPOracle.TodaExistential.Timed.RawPorts
