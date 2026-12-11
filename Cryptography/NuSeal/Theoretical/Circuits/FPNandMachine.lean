import Theoretical.Circuits.FPNandPins
import Complexitylib.Circuits.Unrolling

/-! One shared deterministic output-bit machine, queried with a unary index.
This is a nonuniform NAND-family construction; no circuit-generator claim is made. -/
namespace NuSeal.Exploration.FPNand
open Complexity CircuitUnrolling
open NuSeal.NandArithmetic

/-- A single language containing all indices of all inputs of `f`. -/
def outputBitLanguage (f : List Bool → List Bool) : Language :=
  {z | (f (pairFst z))[(pairSnd z).length]?.getD false = true}

 theorem outputBitLanguage_mem_P {f : List Bool → List Bool} (hf : f ∈ FP) :
    outputBitLanguage f ∈ P := by
  exact (FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP hf)
    (UnaryFn.length Cobham.sndBlock_mem_FP)).mem_P

@[simp] theorem outputBitLanguage_pair_spec (f : List Bool → List Bool)
    (x : List Bool) (j : Nat) :
    pair x (List.replicate j true) ∈ outputBitLanguage f ↔
      (f x)[j]?.getD false = true := by
  simp [outputBitLanguage]

/-- All choice bits share literal false; query positions may freely duplicate data wires. -/
def queryLayout (T n j : Nat) : InputWires T (2 * n + 2 + j) (n + 2) where
  choice _ := Fin.natAdd n (0 : Fin 2)
  data := queryWire n j

noncomputable def bitCircuit {k : Nat} (tm : TM k) (T n j : Nat) :
    NuSeal.NandArithmetic.Circuit (n + 1) 1 :=
  (pins n).comp (ComplexityRawToNand.compileLast (n + 2)
    (acceptanceRawCircuit tm.toNTM T (2 * n + 2 + j) (n + 2) (queryLayout T n j))
    (acceptanceRawCircuit_wellFormed tm.toNTM T (2 * n + 2 + j) (n + 2)
      (queryLayout T n j)))

 theorem gates_bitCircuit_le {k : Nat} (tm : TM k) (T n j : Nat) :
    (bitCircuit tm T n j).gates ≤
      3 + 4 * acceptanceSizeCoeff tm.toNTM * (T + 2)^3 := by
  unfold bitCircuit
  rw [NuSeal.NandArithmetic.Circuit.gates_comp, gates_pins]
  have hraw := length_acceptanceRawCircuit_le tm.toNTM T (2*n+2+j) (n+2)
    (queryLayout T n j)
  have hnand := ComplexityRawToNand.gates_compileLast_le (n+2)
    (acceptanceRawCircuit tm.toNTM T (2*n+2+j) (n+2) (queryLayout T n j))
    (acceptanceRawCircuit_wellFormed tm.toNTM T (2*n+2+j) (n+2) (queryLayout T n j))
  calc
    _ ≤ 3 + 4 * (acceptanceRawCircuit tm.toNTM T (2*n+2+j) (n+2)
      (queryLayout T n j)).length := Nat.add_le_add_left hnand 3
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left 4 hraw]

 theorem eval_bitCircuit {k : Nat} (tm : TM k) (T n j : Nat)
    (input : Fin (n + 1) → Bool) :
    (bitCircuit tm T n j).eval input 0 =
      decide ((tm.toNTM.trace T (fun _ => false)
        (tm.toNTM.initCfg (pair (List.ofFn (fun i : Fin n => input i.castSucc))
          (List.replicate j true)))).state = tm.toNTM.qhalt ∧
        (tm.toNTM.trace T (fun _ => false)
          (tm.toNTM.initCfg (pair (List.ofFn (fun i : Fin n => input i.castSucc))
            (List.replicate j true)))).output.cells 1 = Γ.one) := by
  let y : BitString (2*n+2+j) := fun i => (pins n).eval input (queryWire n j i)
  have hy : y.toList = pair (List.ofFn (fun i : Fin n => input i.castSucc))
      (List.replicate j true) := queryWire_list n j input
  have hraw := eval?_acceptanceRawCircuit tm.toNTM T (2*n+2+j) (n+2)
    (queryLayout T n j) y (fun _ => false) ((pins n).eval input)
    (fun _ => rfl) (fun _ => eval_pins_false input)
  have hnand := ComplexityRawToNand.eval_compileLast (n+2)
    (acceptanceRawCircuit tm.toNTM T (2*n+2+j) (n+2) (queryLayout T n j))
    (acceptanceRawCircuit_wellFormed tm.toNTM T (2*n+2+j) (n+2) (queryLayout T n j))
    ((pins n).eval input)
  simp only [BitString.toList] at hraw
  rw [hraw] at hnand
  have h := (Option.some.inj hnand).symm
  change List.ofFn y = _ at hy
  simpa only [bitCircuit, NuSeal.NandArithmetic.Circuit.eval_comp, hy] using h

/-- Correct at every longer horizon, using absorption of the halting state. -/
 theorem bitCircuit_decides {k : Nat} {tm : TM k} {f : List Bool → List Bool}
    {p : Polynomial Nat} (hdec : tm.DecidesInTime (outputBitLanguage f) p.eval)
    (T n j : Nat) (hT : p.eval (2*n+2+j) ≤ T) (input : Fin (n + 1) → Bool) :
    (bitCircuit tm T n j).eval input 0 =
      (f (List.ofFn (fun i : Fin n => input i.castSucc)))[j]?.getD false := by
  let x := List.ofFn (fun i : Fin n => input i.castSucc)
  let z := pair x (List.replicate j true)
  have hz : z.length = 2*n+2+j := by simp [z, x]
  obtain ⟨c, t, ht, hreach, hhalt, hyes, hno⟩ := hdec z
  have htT : t ≤ T := ht.trans (by simpa only [hz] using hT)
  have htrace := tm.toNTM_trace_of_reachesIn hreach hhalt htT (fun _ => false)
  rw [eval_bitCircuit]
  change decide ((tm.toNTM.trace T (fun _ => false) (tm.toNTM.initCfg z)).state =
    tm.toNTM.qhalt ∧ (tm.toNTM.trace T (fun _ => false)
      (tm.toNTM.initCfg z)).output.cells 1 = Γ.one) = _
  have htrace' : tm.toNTM.trace T (fun _ => false) (tm.toNTM.initCfg z) = c := htrace
  have hhalt' : c.state = tm.toNTM.qhalt := hhalt
  rw [htrace']
  by_cases hb : (f x)[j]?.getD false = true
  · have hzmem : z ∈ outputBitLanguage f := (outputBitLanguage_pair_spec f x j).2 hb
    simp only [hhalt', hyes hzmem, and_self, decide_true]
    exact hb.symm
  · have hznot : z ∉ outputBitLanguage f := by simpa [z] using hb
    simp only [hhalt', hno hznot, reduceCtorEq, and_false, decide_false]
    exact (Bool.eq_false_iff.mpr hb).symm

end NuSeal.Exploration.FPNand
