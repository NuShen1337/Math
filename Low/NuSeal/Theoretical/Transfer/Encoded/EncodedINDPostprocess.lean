import Theoretical.Transfer.Encoded.EncodedINDFresh
import Theoretical.Transfer.Quantum.QuantumOracleBackendDeterministic

/-! Executable fair-bit totalization and fixed-index output inversion. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDTwoStage
open EncodedOracleDAG FiniteRealLaw QuantumOracleBackend WrapperResources
open scoped BigOperators

def appendFair : Primitive 3 4 where
  classicalPrivate := 1
  quantumExtra := 0
  code := Code.fairBitsAt 1 (fun _ => 3)
  output := id

theorem appendFair_law_expect (x : Bits 3) (test : Bits 4 → ℝ) :
    (appendFair.law x).expect test =
      (uniform Bool).expect (fun b => test (Fin.append x (fun _ : Fin 1 => b))) := by
  rw [Primitive.law_expectOutput]
  change (Code.fairBitsAt 1 (fun _ => (3 : Fin 4))).expectClassical
    ⟨Fin.append x (fun _ : Fin 1 => false), zeroState 0⟩ test = _
  rw [zeroState_oneQubitBasis, Code.expectClassical_fairBitsAt]
  have hw (v : Bits 1) :
      writeMeasuredBits 1 (fun _ => (3 : Fin 4))
        (Fin.append x (fun _ : Fin 1 => false)) v =
        Fin.append x (fun _ : Fin 1 => v 0) := by
    funext i
    fin_cases i <;> simp [writeMeasuredBits, Function.update, Fin.append, Fin.addCases]
  simp only [hw, Complex.normSq_one, one_mul, pow_one]
  rw [sum_bits_succ]
  simp [expect, uniform]
  ring

def chooseMessageCircuit : NandArithmetic.Circuit 4 1 :=
  NandArithmetic.Circuit.mux.relabel ![2,1,0]

def postCircuit : NandArithmetic.Circuit 4 1 :=
  ((NandArithmetic.Circuit.xor.relabel ![0,1]).fanout
    (chooseMessageCircuit.fanout (NandArithmetic.Circuit.select (fun _ : Fin 1 => 3)))).comp
      NandArithmetic.Circuit.mux

def outputBit (x : Bits 3) (fair : Bool) : Bool :=
  if x 0 = x 1 then fair else if x 2 then x 1 else x 0

theorem postCircuit_eval (x : Bits 3) (fair : Bool) (i : Fin 1) :
    postCircuit.eval (Fin.append x (fun _ : Fin 1 => fair)) i = outputBit x fair := by
  have hx : Fin.append x (fun _ : Fin 1 => fair) = ![x 0,x 1,x 2,fair] := by
    funext j; fin_cases j <;> rfl
  rw [hx]
  norm_num [postCircuit, chooseMessageCircuit, outputBit, Function.comp_def,
    Fin.append, Fin.addCases]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

def postprocess : Primitive 3 1 := appendFair.flatSequence (fromNand postCircuit)

theorem postprocess_law_expect (x : Bits 3) (test : Bits 1 → ℝ) :
    (postprocess.law x).expect test =
      (uniform Bool).expect (fun b => test (fun _ => outputBit x b)) := by
  rw [postprocess, Primitive.flatSequence_law, expect_bind]
  simp only [fromNand_law, expect_pure]
  rw [appendFair_law_expect]
  apply expect_congr
  intro b
  exact congrArg test (funext (fun i => postCircuit_eval x b i))

namespace Adversary
variable {p k : Nat} (A : Adversary p k)

/-- A1 and A2 execute within raw; the independent fair bit is freshly allocated
after that same call. Every outer invocation starts all registers at zero. -/
def fresh : Primitive (p+k) 1 := A.raw.flatSequence postprocess

theorem fresh_law_expect (pub : Bits p) (cipher : Bits k) (test : Bits 1 → ℝ) :
    (A.fresh.law (Fin.append pub cipher)).expect test =
      ∑ path : A.first.Trace,
        A.continuation (A.first.run (A.initial pub) path) cipher
          (fun x => (uniform Bool).expect (fun b => test (fun _ => outputBit x b))) := by
  rw [fresh, Primitive.flatSequence_law, expect_bind]
  simp only [postprocess_law_expect]
  exact A.raw_law_expect pub cipher _

theorem fresh_polynomial {p k : Nat → Nat} (A : ∀ N, Adversary (p N) (k N))
    (h : Polynomial A) : PolynomialFamily (fun N => (A N).fresh) := by
  exact polynomialFamily_flatSequence (fun N => (A N).raw) (fun _ => postprocess)
    (raw_polynomial A h) (polynomiallyBounded_const _)

end Adversary
end NuSeal.EncodedINDTwoStage

#print axioms NuSeal.EncodedINDTwoStage.Adversary.fresh_law_expect
#print axioms NuSeal.EncodedINDTwoStage.Adversary.fresh_polynomial
