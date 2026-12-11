import Theoretical.Primitives.EncodedOTProgramsDecoder

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Resources of the honest OT code families

Polynomial bounds concern the actual widths, fair tapes and NAND counts of the
original algorithms. All quantum code, operand literals and execution clocks
are then bounded by existing concrete compiler theorems. These are bounds for
the proved finite-gate code model; no uniform circuit generator is asserted.
-/
namespace NuSeal.EncodedOTPrograms
open EncodedOracleDAG WrapperResources

theorem constantBit_polynomialFamily (bit : Nat → Bool) :
    QuantumOracleBackend.PolynomialFamily (fun N => constantBit (bit N)) := by
  apply QuantumOracleBackend.polynomialFamily_of_dimensions
  · exact polynomiallyBounded_const 0
  · exact polynomiallyBounded_const 1
  · exact polynomiallyBounded_const 1
  · exact polynomiallyBounded_const 0
  · exact polynomiallyBounded_const 1

namespace Programs

@[simp] theorem receiverQuantum_code_length {r s keyWidth responseWidth : Nat}
    (p : Programs r s keyWidth responseWidth) :
    p.receiverQuantum.code.length = 2 + 4 * r + p.firstCircuit.gates := by
  exact QuantumOracleBackend.fromClassical_code_length p.receiverClassical

@[simp] theorem senderQuantum_code_length {r s keyWidth responseWidth : Nat}
    (p : Programs r s keyWidth responseWidth) :
    p.senderQuantum.code.length = 2 * (keyWidth + 2) + 4 * s + p.senderCircuit.gates := by
  exact QuantumOracleBackend.fromClassical_code_length p.senderClassical

@[simp] theorem decoderQuantum_code_length {r s keyWidth responseWidth : Nat}
    (p : Programs r s keyWidth responseWidth) :
    p.decoderQuantum.code.length = 2 * (1 + (r + responseWidth)) + p.decoderCircuit.gates := by
  simp [decoderQuantum, decoderClassical, QuantumOracleBackend.fromClassical_code_length]

@[simp] theorem receiverFirstQuantum_code_length {r s keyWidth responseWidth : Nat}
    (p : Programs r s keyWidth responseWidth) :
    p.receiverFirstQuantum.code.length = 5 + 4 * r + p.firstCircuit.gates := by
  simp [receiverFirstQuantum, constantBit, QuantumOracleBackend.Code.length,
    QuantumOracleBackend.Primitive.flatSequence_code_length]
  omega

theorem receiverQuantum_polynomialFamily {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded keyWidth)
    (hg : PolynomiallyBounded (fun N => (p N).firstCircuit.gates)) :
    QuantumOracleBackend.PolynomialFamily (fun N => (p N).receiverQuantum) := by
  exact QuantumOracleBackend.fromClassical_polynomialFamily_of_dimensions
    (fun N => (p N).receiverClassical) (polynomiallyBounded_const 1) hk hr hg

theorem senderQuantum_polynomialFamily {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (hs : PolynomiallyBounded s) (hk : PolynomiallyBounded keyWidth)
    (hv : PolynomiallyBounded responseWidth)
    (hg : PolynomiallyBounded (fun N => (p N).senderCircuit.gates)) :
    QuantumOracleBackend.PolynomialFamily (fun N => (p N).senderQuantum) := by
  exact QuantumOracleBackend.fromClassical_polynomialFamily_of_dimensions
    (fun N => (p N).senderClassical)
    (polynomiallyBounded_add hk (polynomiallyBounded_const 2)) hv hs hg

theorem decoderQuantum_polynomialFamily {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (hr : PolynomiallyBounded r) (hv : PolynomiallyBounded responseWidth)
    (hg : PolynomiallyBounded (fun N => (p N).decoderCircuit.gates)) :
    QuantumOracleBackend.PolynomialFamily (fun N => (p N).decoderQuantum) := by
  apply QuantumOracleBackend.fromClassical_polynomialFamily_of_dimensions
    (fun N => (p N).decoderClassical)
    (polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_add hr hv))
    (polynomiallyBounded_const 1) (polynomiallyBounded_const 0)
  simpa only [decoderClassical, NandArithmetic.Circuit.gates_relabel] using hg

theorem receiverFirstQuantum_polynomialFamily {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded keyWidth)
    (hg : PolynomiallyBounded (fun N => (p N).firstCircuit.gates)) :
    QuantumOracleBackend.PolynomialFamily (fun N => (p N).receiverFirstQuantum) := by
  exact QuantumOracleBackend.polynomialFamily_flatSequence
    (fun _ => constantBit false) (fun N => (p N).receiverQuantum)
    (constantBit_polynomialFamily (fun _ => false)) (receiverQuantum_polynomialFamily p hr hk hg)

theorem fixedDecoderQuantum_polynomialFamily {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (choice : Nat → Bool) (tape : ∀ N, Bits (r N))
    (hr : PolynomiallyBounded r) (hv : PolynomiallyBounded responseWidth)
    (hg : PolynomiallyBounded (fun N => (p N).decoderCircuit.gates)) :
    QuantumOracleBackend.PolynomialFamily
      (fun N => (p N).fixedDecoderQuantum (choice N) (tape N)) := by
  apply QuantumOracleBackend.fromClassical_polynomialFamily_of_dimensions
    (fun N => (p N).fixedDecoderClassical (choice N) (tape N))
    hv (polynomiallyBounded_const 1) (polynomiallyBounded_const 1)
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 3)
        (polynomiallyBounded_add (polynomiallyBounded_const 1) hr)) hg)
  intro N
  exact (p N).fixedDecoderClassical_gates_le (choice N) (tape N)

/-- Actual response-only decoder code supplies honest decoder-law admission. -/
theorem honestDecoder_nonuniformPolynomialLaw {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (hcorrect : ∀ N, (p N).Correct) (choice : Nat → Bool) (tape : ∀ N, Bits (r N))
    (hr : PolynomiallyBounded r) (hv : PolynomiallyBounded responseWidth)
    (hg : PolynomiallyBounded (fun N => (p N).decoderCircuit.gates)) :
    QuantumOracleBackend.NonuniformPolynomialLaw (fun N response =>
      FiniteRealLaw.pure (fun _ : Fin 1 =>
        ((p N).toOT (hcorrect N)).decode (choice N) (tape N) response)) := by
  refine ⟨fun N => (p N).fixedDecoderQuantum (choice N) (tape N),
    fixedDecoderQuantum_polynomialFamily p choice tape hr hv hg, ?_⟩
  intro N response
  exact (p N).fixedDecoderQuantum_law (hcorrect N) (choice N) (tape N) response

end Programs
end NuSeal.EncodedOTPrograms
