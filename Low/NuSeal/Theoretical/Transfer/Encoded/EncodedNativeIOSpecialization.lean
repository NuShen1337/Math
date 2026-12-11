import Theoretical.Transfer.Classical.ClassicalOracleBackendResources
import Theoretical.Circuits.EncodedOracleDAGPrimitives
import Theoretical.Circuits.EncodedOracleDAGNand
import Theoretical.Circuits.EncodedOracleDAGWiring

/-!
# Actual classical input/output specialization of one native obfuscator

The constructor below compiles an input NAND circuit, one native classical
obfuscation invocation, and an output NAND circuit into one ordinary classical
primitive. Its law identity is proved from the compiler, not supplied as a
field. The complete raw tape retains the compiler's extra seed bit and all
native coins. There are no hidden semantic parsing or padding operations.

Instantiating `pre` and `post` with checked descriptor/framing circuits constructs
the local source/gcIO programs from the native Obf. This construction does not
identify an arbitrary preexisting program with the result, and does not claim
that a suitable checked framing circuit has already been implemented.
-/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedNativeIOSpecialization
open EncodedOracleDAG FiniteRealLaw WrapperResources

/-- The single operation names exactly the supplied native classical program. -/
def signature (nativeInput nativeOutput : Nat) : Signature where
  Op := Unit
  finite := inferInstance
  inputArity := fun _ => nativeInput
  outputArity := fun _ => nativeOutput

def implementation {nativeInput nativeOutput : Nat}
    (native : ClassicalOracleBackend.Primitive nativeInput nativeOutput) :
    ClassicalOracleBackend.Implementation (signature nativeInput nativeOutput) :=
  fun _ => native

/-- Actual dataflow: input preprocessing, one obfuscation call, output postprocessing. -/
def circuit {localInput nativeInput nativeOutput localOutput : Nat}
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput) :
    EncodedOracleDAG.Circuit (signature nativeInput nativeOutput) localInput localOutput :=
  ((Circuit.ofNand pre).comp (Circuit.oracle (σ := signature nativeInput nativeOutput) ())).comp
    (Circuit.ofNand post)

/-- A complete fair-tape NAND program, rather than a supplied probability law. -/
def specialize {localInput nativeInput nativeOutput localOutput : Nat}
    (native : ClassicalOracleBackend.Primitive nativeInput nativeOutput)
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput) :
    ClassicalOracleBackend.Primitive localInput localOutput :=
  ClassicalOracleBackend.compiledPrimitive (implementation native) (circuit pre post)

@[simp] theorem circuit_constants {localInput nativeInput nativeOutput localOutput : Nat}
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput) :
    (circuit pre post).program.constants = 1 := by
  simp [circuit, Circuit.ofNand]

@[simp] theorem circuit_gates {localInput nativeInput nativeOutput localOutput : Nat}
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput) :
    (circuit pre post).program.gates = pre.gates + post.gates := by
  simp [circuit, Circuit.ofNand, NandArithmetic.Circuit.gates]

@[simp] theorem circuit_oracleCost {localInput nativeInput nativeOutput localOutput : Nat}
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput)
    (price : (signature nativeInput nativeOutput).Op → Nat) :
    (circuit pre post).program.oracleCost price = price () := by
  simp [circuit, Circuit.ofNand]

@[simp] theorem specialize_coins {localInput nativeInput nativeOutput localOutput : Nat}
    (native : ClassicalOracleBackend.Primitive nativeInput nativeOutput)
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput) :
    (specialize native pre post).coins = 1 + native.coins := by
  simp [specialize, ClassicalOracleBackend.compiledPrimitive,
    ClassicalOracleBackend.randomness, ClassicalOracleBackend.coins, implementation]

/-- Exact law, for every raw input including malformed descriptors. The law
retains all failure branches of the actual preprocessing, native program and
postprocessing; no successful-parse conditioning is performed. -/
theorem specialize_law {localInput nativeInput nativeOutput localOutput : Nat}
    (native : ClassicalOracleBackend.Primitive nativeInput nativeOutput)
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput) (x : Bits localInput) :
    (specialize native pre post).law x = (native.law (pre.eval x)).map post.eval := by
  rw [specialize, ClassicalOracleBackend.compiledPrimitive_law]
  simp only [circuit, Circuit.eval_comp, Circuit.eval_ofNand, Circuit.eval_oracle,
    FiniteRealLaw.pure_bind]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind, expect_pure, expect_map]
  rfl

/-- Zero-coin classical implementation of the declared output NAND circuit. -/
def decoder {nativeOutput localOutput : Nat}
    (post : NandArithmetic.Circuit nativeOutput localOutput) :
    ClassicalOracleBackend.Primitive nativeOutput localOutput where
  coins := 0
  circuit := post

@[simp] theorem decoder_law {nativeOutput localOutput : Nat}
    (post : NandArithmetic.Circuit nativeOutput localOutput) (x : Bits nativeOutput) :
    (decoder post).law x = FiniteRealLaw.pure (post.eval x) := by
  have hx (tape : Bits 0) : Fin.append x tape = x := by
    funext i
    exact Fin.append_left x tape i
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law, ClassicalOracleBackend.Primitive.run,
    decoder, expect_map, hx, expect_const, expect_pure]

/-- This is the exact bind-form identity consumed by NativeIO's concrete
decoder-then-tester security bridge. Both programs are constructed here. -/
theorem specialize_law_bind {localInput nativeInput nativeOutput localOutput : Nat}
    (native : ClassicalOracleBackend.Primitive nativeInput nativeOutput)
    (pre : NandArithmetic.Circuit localInput nativeInput)
    (post : NandArithmetic.Circuit nativeOutput localOutput) (x : Bits localInput) :
    (specialize native pre post).law x =
      (native.law (pre.eval x)).bind (decoder post).law := by
  rw [specialize_law]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, expect_bind, decoder_law, expect_pure]

/-- The deterministic output adapter has a derived physical resource bound. -/
theorem decoder_polynomialFamily {nativeOutput localOutput : Nat → Nat}
    (post : ∀ lam, NandArithmetic.Circuit (nativeOutput lam) (localOutput lam))
    (hinput : PolynomiallyBounded nativeOutput) (houtput : PolynomiallyBounded localOutput)
    (hpost : PolynomiallyBounded (fun lam => (post lam).gates)) :
    ClassicalOracleBackend.PolynomialFamily (fun lam => decoder (post lam)) := by
  exact ClassicalOracleBackend.polynomialFamily_of_dimensions _ hinput
    (polynomiallyBounded_const 0) houtput hpost

/-- The measured-resource family bound is derived from actual native code and
the two explicit NAND circuits. All tapes, literal descriptions, wire storage,
physical clocks, and the extra seed bit are charged by compiled_polynomialFamily. -/
theorem specialize_polynomialFamily
    {localInput nativeInput nativeOutput localOutput : Nat → Nat}
    (native : ClassicalOracleBackend.Family nativeInput nativeOutput)
    (pre : ∀ lam, NandArithmetic.Circuit (localInput lam) (nativeInput lam))
    (post : ∀ lam, NandArithmetic.Circuit (nativeOutput lam) (localOutput lam))
    (hnative : ClassicalOracleBackend.PolynomialFamily native)
    (hinput : PolynomiallyBounded localInput) (houtput : PolynomiallyBounded localOutput)
    (hpre : PolynomiallyBounded (fun lam => (pre lam).gates))
    (hpost : PolynomiallyBounded (fun lam => (post lam).gates)) :
    ClassicalOracleBackend.PolynomialFamily
      (fun lam => specialize (native lam) (pre lam) (post lam)) := by
  have hcoins : PolynomiallyBounded (fun lam => (native lam).coins) :=
    polynomiallyBounded_of_le hnative (fun lam => by
      unfold ClassicalOracleBackend.measuredResource
      omega)
  have hgates : PolynomiallyBounded (fun lam => (native lam).circuit.gates) :=
    polynomiallyBounded_of_le hnative (fun lam => by
      unfold ClassicalOracleBackend.measuredResource
      omega)
  have hwidth : PolynomiallyBounded nativeOutput :=
    polynomiallyBounded_of_le hnative (fun lam => by
      unfold ClassicalOracleBackend.measuredResource
      omega)
  apply ClassicalOracleBackend.compiled_polynomialFamily
    (fun lam => implementation (native lam)) (fun lam => circuit (pre lam) (post lam)) hinput houtput
  · simpa only [circuit_constants] using (polynomiallyBounded_const 1)
  · simpa only [circuit_gates] using polynomiallyBounded_add hpre hpost
  · simpa only [circuit_oracleCost, implementation] using hcoins
  · simpa only [circuit_oracleCost, implementation, signature] using
      polynomiallyBounded_add hgates
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hwidth)

end NuSeal.EncodedNativeIOSpecialization

#print axioms NuSeal.EncodedNativeIOSpecialization.signature
#print axioms NuSeal.EncodedNativeIOSpecialization.implementation
#print axioms NuSeal.EncodedNativeIOSpecialization.circuit
#print axioms NuSeal.EncodedNativeIOSpecialization.specialize
#print axioms NuSeal.EncodedNativeIOSpecialization.circuit_constants
#print axioms NuSeal.EncodedNativeIOSpecialization.circuit_gates
#print axioms NuSeal.EncodedNativeIOSpecialization.circuit_oracleCost
#print axioms NuSeal.EncodedNativeIOSpecialization.specialize_coins
#print axioms NuSeal.EncodedNativeIOSpecialization.specialize_law
#print axioms NuSeal.EncodedNativeIOSpecialization.decoder
#print axioms NuSeal.EncodedNativeIOSpecialization.decoder_law
#print axioms NuSeal.EncodedNativeIOSpecialization.specialize_law_bind
#print axioms NuSeal.EncodedNativeIOSpecialization.decoder_polynomialFamily
#print axioms NuSeal.EncodedNativeIOSpecialization.specialize_polynomialFamily
