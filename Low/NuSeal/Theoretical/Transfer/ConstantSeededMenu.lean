import Theoretical.Primitives.EncodedOTSupportMenuResources
import Theoretical.Transfer.Classical.EncodedClassicalOriginalMenuResources

set_option backward.isDefEq.respectTransparency false

/-! # An internal constant-capable reduction frontend, without changing OT keys

The physical receiver accepts exactly the original k-bit challenge. One literal
false wire is appended inside the already supported oracle DAG, after which
the unchanged full menu uses reduction circuits on k+1 wires. This also works
at k=0. No extra primitive key bit, oracle call, randomness, or global key-width
hypothesis is introduced. The exact cost delta is one constant instruction.
-/
noncomputable section
namespace NuSeal.Exploration.ConstantSeededMenu
open EncodedOracleDAG EncodedOTSupportMenu FiniteRealLaw WrapperResources
open scoped BigOperators

variable {count keyWidth : Nat} (inputWidth answerWidth : Fin count → Nat)

/-- Append the internal false seed once, before every menu coordinate. -/
def receiver (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) :
    EncodedOracleDAG.Circuit (signature inputWidth answerWidth) keyWidth 1 :=
  (appendZero keyWidth).comp (EncodedOTSupportMenu.receiver inputWidth answerWidth reduce)

def compileQ (impl : EncodedOTSupportMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) :
    QuantumOracleBackend.Primitive keyWidth 1 := QuantumOracleBackend.flatCompile impl
      (receiver inputWidth answerWidth reduce)

def compileC (impl : EncodedClassicalOriginalMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) :
    ClassicalOracleBackend.Primitive keyWidth 1 := ClassicalOracleBackend.compiledPrimitive impl
      (receiver inputWidth answerWidth reduce)

/-- Pointwise law equality on the original input domain, including k=0. -/
theorem compileQ_seed_law (impl : EncodedOTSupportMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) (key : Bits keyWidth) :
    (compileQ inputWidth answerWidth impl reduce).law key=
      (EncodedOTSupportMenu.compile inputWidth answerWidth impl reduce).law (appendBit key false) := by
  simp only [compileQ,EncodedOTSupportMenu.compile,QuantumOracleBackend.flatCompile_law,
    receiver,Circuit.eval_comp,appendZero_law,FiniteRealLaw.pure_bind]

theorem compileC_seed_law (impl : EncodedClassicalOriginalMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) (key : Bits keyWidth) :
    (compileC inputWidth answerWidth impl reduce).law key=
      (EncodedClassicalOriginalMenu.compile inputWidth answerWidth impl reduce).law (appendBit key false) := by
  simp only [compileC,EncodedClassicalOriginalMenu.compile,ClassicalOracleBackend.compiledPrimitive_law,
    receiver,Circuit.eval_comp,appendZero_law,FiniteRealLaw.pure_bind]

/-- Full fresh-coordinate experiment, retaining the original challenge key. -/
theorem compileQ_full_law (impl : EncodedOTSupportMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) (key : Bits keyWidth) :
    (compileQ inputWidth answerWidth impl reduce).law key=
      (freshRun inputWidth answerWidth impl reduce (appendBit key false)).map
        (fun bits _ => OTSupportReduction.menuOr bits) := by
  rw [compileQ_seed_law,EncodedOTSupportMenu.compile_law]

@[simp] theorem receiver_constants
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) :
    (receiver inputWidth answerWidth reduce).program.constants=count+2 := by
  simp [receiver,Circuit.constants_comp,appendZero,Program.constants,
    EncodedOTSupportMenu.receiver_constants]
  omega

@[simp] theorem receiver_gates
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) :
    (receiver inputWidth answerWidth reduce).program.gates=(∑ i, (reduce i).gates)+3*count := by
  simp [receiver,Circuit.gates_comp,appendZero,Program.gates,
    EncodedOTSupportMenu.receiver_gates]

@[simp] theorem receiver_calls
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) :
    (receiver inputWidth answerWidth reduce).program.calls=count := by
  simp [receiver,Circuit.calls_comp,appendZero,Program.calls,
    EncodedOTSupportMenu.receiver_calls]

@[simp] theorem receiver_oracleCost
    (reduce : ∀ i, NandArithmetic.Circuit (keyWidth+1) (inputWidth i)) (price : Fin count → Nat) :
    (receiver inputWidth answerWidth reduce).program.oracleCost price=∑ i,price i := by
  simp [receiver,Circuit.oracleCost_comp,appendZero,Program.oracleCost,
    EncodedOTSupportMenu.receiver_oracleCost]

section Family
variable {count keyWidth : Nat → Nat}
  (inputWidth answerWidth : ∀ lam, Fin (count lam) → Nat)
  (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam+1) (inputWidth lam i))
  (hkey : PolynomiallyBounded keyWidth)
  (hcount : PolynomiallyBounded count)
  (hgates : PolynomiallyBounded (fun lam => ∑ i, (reduce lam i).gates))

include hkey hcount hgates in
theorem compileQ_polynomialFamily
    (impl : ∀ lam, EncodedOTSupportMenu.Implementation (inputWidth lam) (answerWidth lam))
    (hprimitive : PolynomiallyBounded (fun lam => ∑ i, (impl lam i).measuredResource)) :
    QuantumOracleBackend.PolynomialFamily (fun lam =>
      compileQ (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam)) := by
  apply QuantumOracleBackend.flatCompiled_polynomialFamily impl
    (fun lam => receiver (inputWidth lam) (answerWidth lam) (reduce lam)) hkey
    (polynomiallyBounded_const 1)
  · simpa only [receiver_constants] using polynomiallyBounded_add hcount (polynomiallyBounded_const 2)
  · simpa only [receiver_gates] using polynomiallyBounded_add hgates
      (polynomiallyBounded_mul (polynomiallyBounded_const 3) hcount)
  · simpa only [receiver_calls] using hcount
  · obtain ⟨bound, hbound⟩ := hprimitive
    refine ⟨bound, fun lam => ?_⟩
    exact (receiver_oracleCost (inputWidth lam) (answerWidth lam) (reduce lam)
      (fun op => (impl lam op).measuredResource)).le.trans (hbound lam)

include hkey hcount hgates in
theorem compileC_polynomialFamily
    (impl : ∀ lam, EncodedClassicalOriginalMenu.Implementation (inputWidth lam) (answerWidth lam))
    (hprimitive : PolynomiallyBounded (fun lam => ∑ i, (impl lam i).measuredResource)) :
    ClassicalOracleBackend.PolynomialFamily (fun lam =>
      compileC (inputWidth lam) (answerWidth lam) (impl lam) (reduce lam)) := by
  apply EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily impl
    (fun lam => receiver (inputWidth lam) (answerWidth lam) (reduce lam)) hkey
    (polynomiallyBounded_const 1)
  · simpa only [receiver_constants] using polynomiallyBounded_add hcount (polynomiallyBounded_const 2)
  · simpa only [receiver_gates] using polynomiallyBounded_add hgates
      (polynomiallyBounded_mul (polynomiallyBounded_const 3) hcount)
  · obtain ⟨bound, hbound⟩ := hprimitive
    refine ⟨bound, fun lam => ?_⟩
    exact (receiver_oracleCost (inputWidth lam) (answerWidth lam) (reduce lam)
      (fun op => (impl lam op).measuredResource)).le.trans (hbound lam)
end Family

end NuSeal.Exploration.ConstantSeededMenu

#print axioms NuSeal.Exploration.ConstantSeededMenu.compileQ_seed_law
#print axioms NuSeal.Exploration.ConstantSeededMenu.compileC_seed_law
#print axioms NuSeal.Exploration.ConstantSeededMenu.receiver_constants
#print axioms NuSeal.Exploration.ConstantSeededMenu.compileQ_polynomialFamily
#print axioms NuSeal.Exploration.ConstantSeededMenu.compileC_polynomialFamily
