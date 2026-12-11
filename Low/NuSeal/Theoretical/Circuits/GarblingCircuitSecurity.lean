import Theoretical.Circuits.GarblingCircuitCompiler
import Theoretical.Primitives.GarblingSecurity

/-!
# Garbling security specialized to the concrete NAND implementation

The public compiler is constructed, not assumed. The cryptographic hypotheses
and admission of the complete reduction tests remain explicit. No claim is made
that arbitrary first-message functions or cryptographic kernels are machines.
-/
namespace NuSeal.GarblingCircuit
open NandArithmetic Garbling FiniteRealLaw

/-- The image-to-guard iO step is equal on every raw fixed-width input and has
exactly the same measured NAND size. -/
theorem switched_equal_function_size {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (hseparated : ∀ r0 r1, first f false r0 ≠ first f true r1)
    (c : Bounded a o cg) (input mask : Bits a) (selected hidden : Fin a → Bits r) :
    run (compile f (.image c mask (switchedImages (first f) input selected hidden))) =
      run (compile (cg := cg) f (.guard (evaluate c input) (xorMask input mask) selected)) ∧
    size (compile f (.image c mask (switchedImages (first f) input selected hidden))) =
      size (compile (cg := cg) f (.guard (evaluate c input) (xorMask input mask) selected)) := by
  constructor
  · rw [compile_run, compile_run]
    exact switched_raw_verifier_eq parse (first f) hseparated (evaluate c) input mask selected hidden
  · exact compile_equal_size f _ _

/-- Equality holds for every NAND output bit, including the rejected payload. -/
theorem switched_equal_output_bits {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (hseparated : ∀ r0 r1, first f false r0 ≠ first f true r1)
    (c : Bounded a o cg) (input mask : Bits a) (selected hidden : Fin a → Bits r)
    (x : Raw a r) :
    (fun i => (compile f (.image c mask
      (switchedImages (first f) input selected hidden)) i).eval (pinned x)) =
      (fun i => (compile (cg := cg) f
        (.guard (evaluate c input) (xorMask input mask) selected) i).eval (pinned x)) := by
  rw [compile_eval_encoded, compile_eval_encoded]
  apply congrArg encodeOutput
  exact congrFun (switched_raw_verifier_eq parse (first f) hseparated
    (evaluate c) input mask selected hidden) x

/-- Concrete honest execution needs no separate parser, serializer, or padding certificate. -/
theorem honest_correct {a r k o fg cg : Nat} {Code : Type*} [Fintype Code]
    (f : Bounded (1+r) k fg)
    (obfuscate : Executable a r k o fg cg → FiniteRealLaw Code)
    (execute : Code → Raw a r → Option (Bits o))
    (hcorrect : IOPrimitiveCorrect run obfuscate execute)
    (c : Bounded a o cg) (input mask : Bits a) (tapes : Tapes a (Bits r)) (code : Code)
    (hsupport : 0 < (obfuscate (compile f
      (.image c mask (honestImages (first f) tapes)))).weight code) :
    execute code (encodeLabels (honestLabels input mask tapes)) = some (evaluate c input) := by
  exact Garbling.honest_obfuscated_correct (first f) evaluate parse encodeLabels parse_encode
    (capacity a k o fg cg) (compiler f) obfuscate execute hcorrect c input mask tapes code hsupport

/-- Actual receiver/iO primitive comparisons yield the original linear hybrid
loss for the explicit NAND-code garbler. No PaddedCompiler parameter remains. -/
theorem privacy_bound {a r k o fg cg : Nat} {Code : Type*} [Fintype Code]
    (f : Bounded (1+r) k fg)
    (obfuscate : Executable a r k o fg cg → FiniteRealLaw Code)
    (allowedReceiver : Fin a → Test (Bits k) → Prop) (allowedIO : Test Code → Prop)
    (rho delta : ℝ)
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rho
      ((uniform (Bits r)).map (first f false)) ((uniform (Bits r)).map (first f true)))
    (hio : IOPrimitiveBound run size obfuscate allowedIO delta)
    (hseparated : ∀ r0 r1, first f false r0 ≠ first f true r1)
    (c : Bounded a o cg) (input : Bits a) (test : Test (View a (Bits r) Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform (Bits r)) (hiddenEncoder (first f) j.val) j
        (receiverTest (first f) (obfuscate ∘ compile f) c input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw (first f) (obfuscate ∘ compile f) c input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ compile f) (evaluate c input)).kernelAcceptance test|
      ≤ (a : ℝ)*rho+delta := by
  exact Garbling.privacy_bound (first f) evaluate parse (capacity a k o fg cg) (compiler f)
    obfuscate allowedReceiver allowedIO rho delta hreceiver hio hseparated c input test
    hreceiverTest hioTest

/-- Primitive OT specialization: support separation follows from sender security.
`hfirst` identifies the OT implementation with its actual NAND first-message
circuit, rather than supplying a compiler for an arbitrary semantic function. -/
theorem privacy_from_ot {a r k o fg cg : Nat} {Code ST Response : Type*}
    [Fintype Code] [Fintype ST] [Nonempty ST] [Fintype Response]
    (f : Bounded (1+r) k fg) (ot : TwoMessageOT (Bits r) ST (Bits k) Response)
    (hfirst : ot.first = first f)
    (obfuscate : Executable a r k o fg cg → FiniteRealLaw Code)
    (allowedSender : (Response → Bool) → Prop)
    (allowedReceiver : Fin a → Test (Bits k) → Prop) (allowedIO : Test Code → Prop)
    (rhoSender rhoReceiver delta : ℝ)
    (hsender : ot.SenderBound allowedSender rhoSender) (hrhoSender : rhoSender < 1)
    (hdecoder : ∀ choice receiver, allowedSender (ot.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (Bits r)).map (first f false)) ((uniform (Bits r)).map (first f true)))
    (hio : IOPrimitiveBound run size obfuscate allowedIO delta)
    (c : Bounded a o cg) (input : Bits a) (test : Test (View a (Bits r) Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform (Bits r)) (hiddenEncoder (first f) j.val) j
        (receiverTest (first f) (obfuscate ∘ compile f) c input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw (first f) (obfuscate ∘ compile f) c input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ compile f) (evaluate c input)).kernelAcceptance test|
      ≤ (a : ℝ)*rhoReceiver+delta := by
  have hs := ot.first_messages_separated allowedSender rhoSender hsender hrhoSender hdecoder
  rw [hfirst] at hs
  exact privacy_bound f obfuscate allowedReceiver allowedIO rhoReceiver delta hreceiver hio hs
    c input test hreceiverTest hioTest

end NuSeal.GarblingCircuit
