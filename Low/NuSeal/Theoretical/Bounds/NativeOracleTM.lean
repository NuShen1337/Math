import Complexitylib.Models.TuringMachine.Oracle
import Complexitylib.Circuits.Unrolling.Transition.Fragment
import Theoretical.Circuits.ComplexityRawToNand
import Theoretical.Bounds.NativeClockedTime

/-! Bounded configurations of the library sequential oracle TM. The dedicated
query tape occupies the extra work-tape slot during ordinary transitions. -/
noncomputable section
namespace NuSeal.SequentialOracleTM

open Complexity Complexity.CircuitUnrolling
open EncodedOracleDAG Exploration.ComplexityRawToNand

variable {k : ℕ} (m : OracleTM k)

def localMachine : NTM (k+1) where
  Q := m.Q
  decEq := m.decEq
  finQ := m.finQ
  qstart := m.qstart
  qhalt := m.qhalt
  δ := fun _ q i w o =>
    let d := m.localTransition q i (w 0) (fun j => w j.succ) o
    (d.nextState, Fin.cons d.queryWrite d.workWrites, d.outputWrite,
      d.inputDir, Fin.cons d.queryDir d.workDirs, d.outputDir)
  δ_right_of_start := by
    intro _ q i w o
    obtain ⟨hi,hq,hw,ho⟩ := m.localTransition_right_of_start q i (w 0) (fun j => w j.succ) o
    refine ⟨hi, ?_, ho⟩
    intro j
    refine Fin.cases hq (fun j => ?_) j
    exact hw j

def asCfg (c : OracleCfg k m.Q) : Cfg (k+1) (localMachine m).Q :=
  ⟨c.state, c.input, Fin.cons c.query c.work, c.output⟩

def encode (T : ℕ) (c : OracleCfg k m.Q) : Bits (configWidth (localMachine m) T) :=
  fun i => ((configAtomEquiv (localMachine m) T).symm i).value (asCfg m c)

theorem encode_atom (T : ℕ) (c : OracleCfg k m.Q) (a : ConfigAtom (localMachine m) T) :
    encode m T c (configAtomEquiv (localMachine m) T a) = a.value (asCfg m c) := by
  unfold encode
  rw [Equiv.symm_apply_apply]

theorem local_agrees (o : BooleanOracle) (c d : OracleCfg k m.Q)
    (hq : m.queryTransition c.state = none) (hs : m.step o c = some d) (coin : Bool) :
    choiceStep (localMachine m) coin (asCfg m c) = asCfg m d := by
  by_cases h : c.state = m.qhalt
  · simp [OracleTM.step,h] at hs
  · unfold OracleTM.step at hs
    rw [ite_eq_right h,hq] at hs
    injection hs with he
    subst d
    simp only [choiceStep, NTM.trace, asCfg, localMachine, h, ite_false,
      Fin.cons_zero, Fin.cons_succ]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

section LocalCircuit
variable (tm : NTM k) (T : ℕ)
local notation "W" => configWidth tm T
local notation "R" => (stepFragment tm T 0 W (W+1))

private theorem hwf : (R).TopologicallyWellFormed (W+1) :=
  stepFragment_topologicallyWellFormed tm T 0 W (W+1) (by omega) (by omega)

private def successorWire (i : Fin W) : Fin ((W+1)+(R).length) :=
  ⟨stepOutputBase tm T 0 W (W+1)+i.val, by
    have h := stepOutputEnd_eq tm T 0 W (W+1)
    have hi := i.isLt
    rw [length_stepFragment]
    omega⟩

def localNand : NandArithmetic.Circuit (W+1) W :=
  compileOutputs (W+1) R (hwf tm T) (successorWire tm T)

theorem localNand_gates :
    (localNand tm T).gates ≤ 4 * stepSizeCoeff tm * (T+2)^2 := by
  have h := gates_compileOutputs_le (W+1) R (hwf tm T) (successorWire tm T)
  rw [length_stepFragment] at h
  exact h.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 (stepFragmentSize_le tm T 0 W))

theorem localNand_eval (c : Cfg k tm.Q) (hheads : HeadsLt T c) (coin : Bool) :
    (localNand tm T).eval
      (Fin.append (fun i => ((configAtomEquiv tm T).symm i).value c) (fun _ : Fin 1 => coin)) =
      fun i => ((configAtomEquiv tm T).symm i).value (choiceStep tm coin c) := by
  let x : Bits (W+1) :=
    Fin.append (fun i => ((configAtomEquiv tm T).symm i).value c) (fun _ : Fin 1 => coin)
  have hcoin : (Array.ofFn x)[W]? = some coin := by
    simp only [Array.getElem?_ofFn, dite_eq_left (Nat.lt_succ_self W)]
    exact congrArg some (Fin.append_right _ _ (0 : Fin 1))
  have hc : EncodesConfig tm T 0 (Array.ofFn x) c := by
    intro a
    rw [show configWire tm T 0 a = (configAtomEquiv tm T a).val by
      simp [configWire, configAtomEquiv_apply_val]]
    have hb : (configAtomEquiv tm T a).val < W+1 := Nat.lt_trans (configAtomEquiv tm T a).isLt (Nat.lt_succ_self W)
    simp only [Array.getElem?_ofFn, dite_eq_left hb]
    change some (x ((configAtomEquiv tm T a).castAdd 1)) = _
    simp [x]
  obtain ⟨out,he,_,_,ho⟩ := evalAux?_stepFragment_of_encodes tm T 0 W (W+1)
    coin (Array.ofFn x) c (by simp) hcoin hc (by omega) (by omega) hheads
  funext i
  let a := (configAtomEquiv tm T).symm i
  have hi : configIndex tm T a = i.val := by
    rw [← configAtomEquiv_apply_val, Equiv.apply_symm_apply]
  have hs := eval_compileOutputs (W+1) R (hwf tm T) (successorWire tm T) x i
  rw [he] at hs
  have hout := ho a
  rw [configWire_stepOutputBase,hi] at hout
  exact Option.some.inj (hs.symm.trans hout)

end LocalCircuit

end NuSeal.SequentialOracleTM
