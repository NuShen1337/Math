import Theoretical.Compiler.CompilerFwdCircuitResources
import Theoretical.Circuits.ConcreteFramedVerifierTM2

set_option backward.isDefEq.respectTransparency false

/-!
# Actual ordinary-input TM2 for the original forward witness

The machine writes the finite NAND program and runs the proved interpreter.
Its source bits are exactly descriptor, original public tape, and planted point;
its output is literally the original guarded witness. The common polynomials
charge every gate address, output address, control-table row, and transition.
This is a nonuniform family, not a uniform code-generation or QPT theorem.
-/
noncomputable section
namespace NuSeal.CompilerFwdCircuit
open Compiler NandArithmetic Turing Computability

theorem literalEnvelope (L K G : Nat) (hG : G ≤ 200000*(L+1)^6)
    (hK : K ≤ 513*(L+1)^2) :
    L+G*(2*(L+G)+3)+K*(L+G+2)+3 ≤ 1000000000000*(L+1)^12 := by
  let u := L+1
  let v := u^6
  have hu : 1 ≤ u := by omega
  have hv : 1 ≤ v := by
    have hp : 0 < v := by dsimp only [v]; positivity
    omega
  have hL : L ≤ v := (by omega : L ≤ u).trans (le_self_pow hu (by decide : 6 ≠ 0))
  have hK' : K ≤ 513*v := hK.trans
    (Nat.mul_le_mul_left _ (pow_le_pow_right' hu (by decide : 2 ≤ 6)))
  have hG' : G ≤ 200000*v := hG
  have hA : 2*(L+G)+3 ≤ 400005*v := by omega
  have hB : L+G+2 ≤ 200003*v := by omega
  have hp := Nat.mul_le_mul hG' hA
  have ho := Nat.mul_le_mul hK' hB
  have hv2 : v ≤ v^2 := le_self_pow hv (by decide : 2 ≠ 0)
  have h : L+G*(2*(L+G)+3)+K*(L+G+2)+3 ≤ 1000000000000*v^2 := by nlinarith
  simpa only [v, u, ← pow_mul] using h

/-- All unary-address program bits, including the original output framing. -/
theorem witnessCircuit_literalSize_le_input {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    NandTM2Framing.literalSize (witnessCircuit g N) ≤ 1000000000000*(inputLength g N+1)^12 :=
  (NandTM2Framing.literalSize_le _).trans (literalEnvelope _ _ _
    (witnessCircuit_gates_le_input g N) (outputLength_le_inputPolynomial g N))

/-- Serialized start label and the entire finite transition/control table. -/
theorem witnessCircuit_controlBits_le_input {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    (ConcreteFramedVerifierTM2.controlBits (witnessCircuit g N)).length ≤
      (434*1000000000030^2)*(inputLength g N+1)^24 := by
  have h1 : 1 ≤ (inputLength g N+1)^12 := by
    have hp : 0 < (inputLength g N+1)^12 := by positivity
    omega
  have hl := witnessCircuit_literalSize_le_input g N
  have hb : NandTM2Framing.literalSize (witnessCircuit g N)+30 ≤
      1000000000030*(inputLength g N+1)^12 := by omega
  calc
    _ ≤ 434*(NandTM2Framing.literalSize (witnessCircuit g N)+30)^2 :=
      ConcreteFramedVerifierTM2.controlBits_bound _
    _ ≤ 434*(1000000000030*(inputLength g N+1)^12)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
    _ = _ := by
      generalize inputLength g N + 1 = u
      ring

/-- A graph-independent degree-24 polynomial in ordinary input length. -/
theorem witnessCircuit_clock_le_input {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    NandTM2Framing.totalClock (witnessCircuit g N) ≤
      (24*1000000000001^2)*(inputLength g N+1)^24 := by
  have hl := witnessCircuit_literalSize_le_input g N
  have hL : inputLength g N ≤ (inputLength g N+1)^12 :=
    (by omega : inputLength g N ≤ inputLength g N+1).trans
      (le_self_pow (by omega : 1 ≤ inputLength g N+1) (by decide : 12 ≠ 0))
  have hb : inputLength g N+NandTM2Framing.literalSize (witnessCircuit g N) ≤
      1000000000001*(inputLength g N+1)^12 := by omega
  have ht := NandTM2Framing.totalClock_le (witnessCircuit g N) (fun _ => false)
  simp only [List.length_ofFn] at ht
  calc
    _ ≤ 24*(inputLength g N+NandTM2Framing.literalSize (witnessCircuit g N))^2 := ht
    _ ≤ 24*(1000000000001*(inputLength g N+1)^12)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
    _ = _ := by
      generalize inputLength g N + 1 = u
      ring

/-- Concrete execution on all ordinary bitstrings, without accepting-point or
honest-trace certificates in the input. -/
def witnessOutputsInTime {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (x : Fin (inputLength g N) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (witnessCircuit g N))
      (List.ofFn x) (some (List.ofFn (witnessFunction g N x)))
      ((24*1000000000001^2)*(inputLength g N+1)^24) where
  steps := NandTM2Framing.totalClock (witnessCircuit g N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, witnessCircuit_eval_all] using
      (NandTM2Framing.outputsInExactTime (witnessCircuit g N) x).evals_in_steps
  steps_le_m := witnessCircuit_clock_le_input g N

/-- The same common polynomial works for every graph and public index. -/
def witnessComputableInPolyTime {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (inputLength g N)).encode
      (NandTM2.vectorEncoding (CompiledPublicData.length g N)).encode (witnessFunction g N) where
  tm := NandTM2Framing.circuitMachine (witnessCircuit g N)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C (24*1000000000001^2) * (Polynomial.X+1)^24
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (witnessCircuit g N))
      (List.map id (List.ofFn x)) (some (List.map id (List.ofFn (witnessFunction g N x)))) _
    simpa [NandTM2.vectorEncoding] using witnessOutputsInTime g N x

/-- Direct honest-format endpoint: same actual machine and original witness. -/
def originalWitnessOutputsInTime {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N) (point : Fin a → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (witnessCircuit g N))
      (List.ofFn (input g N code tape point))
      (some (List.ofFn (CompiledPublicData.witness g N point code tape)))
      ((24*1000000000001^2)*(inputLength g N+1)^24) where
  steps := NandTM2Framing.totalClock (witnessCircuit g N)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, witnessCircuit_eval] using
      (NandTM2Framing.outputsInExactTime (witnessCircuit g N) (input g N code tape point)).evals_in_steps
  steps_le_m := witnessCircuit_clock_le_input g N

/-- Full resources are independent of code, randomness, and planted point. -/
theorem witness_resources {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    let c := witnessCircuit g N
    let L := inputLength g N
    c.gates ≤ 200000*(L+1)^6 ∧
      NandTM2Framing.literalSize c ≤ 1000000000000*(L+1)^12 ∧
      (ConcreteFramedVerifierTM2.controlBits c).length ≤ (434*1000000000030^2)*(L+1)^24 ∧
      NandTM2Framing.totalClock c ≤ (24*1000000000001^2)*(L+1)^24 :=
  ⟨witnessCircuit_gates_le_input g N, witnessCircuit_literalSize_le_input g N,
    witnessCircuit_controlBits_le_input g N, witnessCircuit_clock_le_input g N⟩

end NuSeal.CompilerFwdCircuit
