import Theoretical.Transfer.Classical.EncodedClassicalOriginalBackendBudget
import Theoretical.Transfer.Encoded.EncodedOriginalClassicalCrypto

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Classical implementations of the original primitive alphabet. Every
sampler is an explicit fair-tape NAND program and every comparison with the
quantum embedding is an all-input equality of derived laws. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalPrimitives
open EncodedOracleDAG FiniteRealLaw WrapperResources
open ClassicalOracleBackend

def fairBits (n : Nat) : Primitive 0 n where
  coins := n
  circuit := NandArithmetic.Circuit.select (Fin.natAdd 0)

@[simp] theorem fairBits_run (n : Nat) (x : Bits 0) (tape : Bits n) :
    (fairBits n).run x tape = tape := by
  funext i
  change Fin.append x tape (i.natAdd 0) = tape i
  simp only [Fin.append_right]

@[simp] theorem fairBits_law (n : Nat) (x : Bits 0) :
    (fairBits n).law x = uniform (Bits n) := by
  change (uniform (Bits n)).map ((fairBits n).run x) = _
  have hrun : (fairBits n).run x = id := funext (fairBits_run n x)
  rw [hrun, map_id]

theorem fairBits_polynomialFamily (n : Nat → Nat) (hn : PolynomiallyBounded n) :
    PolynomialFamily (fun N => fairBits (n N)) := by
  apply polynomialFamily_of_dimensions _ (polynomiallyBounded_const 0) hn hn
  exact polynomiallyBounded_const 0

def sumImplementation {σ τ : Signature} (left : Implementation σ) (right : Implementation τ) :
    Implementation (sumSignature σ τ)
  | .inl op => left op
  | .inr op => right op

theorem semantics_sumImplementation {σ τ : Signature}
    (left : Implementation σ) (right : Implementation τ) :
    semantics (sumImplementation left right) = sumSemantics (semantics left) (semantics right) := by
  funext op
  cases op <;> rfl

def backendImplementation {L k w contextWidth tapeWidth : Nat}
    (fresh : Primitive (contextWidth+L*w) 1) :
    Implementation (EncodedCommonOracle.backendSignature L k w contextWidth tapeWidth)
  | .freshPrepEval => fresh
  | .fairBit => fairBits 1
  | .payloadTape => fairBits tapeWidth
  | .menuTape => fairBits k

theorem backendImplementation_law_eq {L k w contextWidth tapeWidth : Nat}
    (fresh : Primitive (contextWidth+L*w) 1) :
    semantics (backendImplementation (k := k) (tapeWidth := tapeWidth) fresh) =
      QuantumOracleBackend.semantics (QuantumOracleBackend.Common.backendImplementation
        (k := k) (tapeWidth := tapeWidth) (QuantumOracleBackend.fromClassical fresh)) := by
  funext op x
  cases op with
  | freshPrepEval => exact (QuantumOracleBackend.fromClassical_law fresh x).symm
  | fairBit => exact (fairBits_law 1 x).trans (QuantumOracleBackend.fairBits_law 1 x).symm
  | payloadTape => exact (fairBits_law tapeWidth x).trans (QuantumOracleBackend.fairBits_law tapeWidth x).symm
  | menuTape => exact (fairBits_law k x).trans (QuantumOracleBackend.fairBits_law k x).symm

def receiverSignature (keyWidth : Nat) : Signature where
  Op := Unit
  finite := inferInstance
  inputArity _ := 1
  outputArity _ := keyWidth

/-- Two literal bits feed the honest false-choice first-message algorithm. -/
def receiverFirstCircuit (keyWidth : Nat) : Circuit (receiverSignature keyWidth) 0 keyWidth where
  wires := 2+keyWidth
  program := .oracle (.const (.const (.inputs 0) false) true) () (fun _ => 0) 1
  output := Fin.natAdd 2

def receiverFirst {r s keyWidth responseWidth : Nat}
    (p : EncodedOTPrograms.Programs r s keyWidth responseWidth) : Primitive 0 keyWidth :=
  compiledPrimitive (fun _ : (receiverSignature keyWidth).Op => p.receiverClassical)
    (receiverFirstCircuit keyWidth)

theorem receiverFirst_law {r s keyWidth responseWidth : Nat}
    (p : EncodedOTPrograms.Programs r s keyWidth responseWidth) (hcorrect : p.Correct)
    (x : Bits 0) : (receiverFirst p).law x = (p.toOT hcorrect).receiverLaw false := by
  rw [receiverFirst, compiledPrimitive_law]
  rw [← p.receiverClassical_law hcorrect (fun _ => false)]
  have ht : appendBit (appendBit x false) true (1 : Fin 2) = true :=
    appendBit_new _ _
  have hf : appendBit (appendBit x false) true (0 : Fin 2) = false := by
    change appendBit (appendBit x false) true ((Fin.last 0).castSucc) = false
    rw [appendBit_old, appendBit_new]
  apply eq_of_expect_eq
  intro test
  simp [receiverFirstCircuit, Circuit.eval, Program.eval, semantics,
    ht, hf, expect_bind, expect_map, expect_pure]
  rfl

theorem receiverFirst_polynomialFamily
    {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, EncodedOTPrograms.Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded keyWidth)
    (hg : PolynomiallyBounded (fun N => (p N).firstCircuit.gates)) :
    PolynomialFamily (fun N => receiverFirst (p N)) := by
  apply compiled_polynomialFamily
    (fun N (_ : (receiverSignature (keyWidth N)).Op) => (p N).receiverClassical)
    (fun N => receiverFirstCircuit (keyWidth N))
    (polynomiallyBounded_const 0) hk
    (polynomiallyBounded_const 2) (polynomiallyBounded_const 0)
  · simpa only [receiverFirstCircuit, Program.oracleCost, EncodedOTPrograms.Programs.receiverClassical,
      Nat.zero_add] using hr
  · simpa only [receiverFirstCircuit, Program.oracleCost, EncodedOTPrograms.Programs.receiverClassical,
      receiverSignature, Nat.zero_add] using
      polynomiallyBounded_add hg (polynomiallyBounded_mul (polynomiallyBounded_const 2) hk)

end NuSeal.EncodedClassicalOriginalPrimitives

#print axioms NuSeal.EncodedClassicalOriginalPrimitives.fairBits
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.fairBits_run
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.fairBits_law
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.sumImplementation
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.semantics_sumImplementation
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.backendImplementation
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.backendImplementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.receiverSignature
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.receiverFirstCircuit
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.receiverFirst
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.receiverFirst_law
#print axioms NuSeal.EncodedClassicalOriginalPrimitives.receiverFirst_polynomialFamily
