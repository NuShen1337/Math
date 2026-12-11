import Theoretical.Circuits.FinalSourceMatrixCircuitOriginal
import Theoretical.Circuits.FinalSourceMatrixTM2

/-! # Actual polynomial raw-matrix recovery families
Fixed polynomial envelopes for source dimensions and compiler input sizes
produce fixed polynomial clocks and full finite controls. The machine at each
index is independent of all source entries and random descriptor values.
Uniform circuit generation is a separate claim, not assumed here.
-/
set_option maxHeartbeats 1200000
noncomputable section
namespace NuSeal.FinalSourceMatrixCircuit
open Compiler CompilerSignedPayload NandArithmetic Turing WrapperResources SourceEncoding
attribute [local irreducible] recoveryCircuit commonExtractionCircuit circuit

theorem gatePolynomial_polynomiallyBounded {r d t b : Nat → Nat}
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d)
    (ht : PolynomiallyBounded t) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun N => gatePolynomial (r N) (d N) (t N) (b N)) := by
  have hw : PolynomiallyBounded (fun N => 2*b N+r N*d N+r N+2) :=
    polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)
        (polynomiallyBounded_mul hr hd)) hr) (polynomiallyBounded_const 2)
  have hsum : PolynomiallyBounded (fun N =>
      (r N+1)*(2*b N+5+19*(2*b N+r N*d N+r N+2))+1) :=
    polynomiallyBounded_add (polynomiallyBounded_mul
      (polynomiallyBounded_add hr (polynomiallyBounded_const 1))
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)
          (polynomiallyBounded_const 5))
        (polynomiallyBounded_mul (polynomiallyBounded_const 19) hw)))
      (polynomiallyBounded_const 1)
  have hrow : PolynomiallyBounded (fun N =>
      4*((r N+1)*(2*b N+5+19*(2*b N+r N*d N+r N+2))+1) +
        40*(2*b N+r N*d N+r N+2)+4) :=
    polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 4) hsum)
      (polynomiallyBounded_mul (polynomiallyBounded_const 40) hw))
      (polynomiallyBounded_const 4)
  have hsquare : PolynomiallyBounded (fun N =>
      21*b N*(2*b N+1)+3+19*(2*b N+r N*d N+r N+2)) :=
    polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 21) hb)
        (polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) hb)
          (polynomiallyBounded_const 1))) (polynomiallyBounded_const 3))
      (polynomiallyBounded_mul (polynomiallyBounded_const 19) hw)
  exact polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_mul ht hd) hrow)
    (polynomiallyBounded_mul (polynomiallyBounded_mul hr hd) hsquare))
    (polynomiallyBounded_mul (polynomiallyBounded_const 20) hw)) (polynomiallyBounded_const 4)

theorem gateBound_polynomiallyBounded {r d t B : Nat → Nat}
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d)
    (ht : PolynomiallyBounded t) (hb : PolynomiallyBounded (fun N => magnitudeWidth (B N))) :
    PolynomiallyBounded (fun N => gateBound (r N) (d N) (t N) (B N)) := by
  simpa only [gateBound_polynomial] using gatePolynomial_polynomiallyBounded hr hd ht hb

/-- A polynomial bit-width suffices; the numeric radius need not be polynomial. -/
theorem bitLength_polynomiallyBounded {r d B : Nat → Nat}
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d)
    (hb : PolynomiallyBounded (fun N => magnitudeWidth (B N))) :
    PolynomiallyBounded (fun N => SourceEncoding.bitLength (r N) (d N) (B N)) := by
  unfold SourceEncoding.bitLength
  exact polynomiallyBounded_mul (polynomiallyBounded_mul hr hd)
    (polynomiallyBounded_add hb (polynomiallyBounded_const 1))

/-- One genuinely executed machine per public dimension index, simultaneously
for all source matrices, masks, ordinary compiler tapes and witnesses. -/
theorem recovery_family_implementation {s m r d t B F security : Nat → Nat}
    (g : ∀ N, EvaluatorGraph (s N) (SourceEncoding.bitLength (r N) (d N) (B N)) (m N))
    (hL : PolynomiallyBounded (fun N => compiledInputLength (g N) (security N)))
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d)
    (ht : PolynomiallyBounded t) (hb : PolynomiallyBounded (fun N => magnitudeWidth (B N))) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (recoveryCircuit (t := t N) (g N) (security N) (F N))).length ≤ control.eval N ∧
      ∀ x : Fin (recoveryInputLength (g N) (security N) (t N) (r N)) → Bool,
        Nonempty (TM2OutputsInTime
          (NandTM2Framing.circuitMachine (recoveryCircuit (t := t N) (g N) (security N) (F N)))
          (List.ofFn x)
          (some (List.ofFn (FinalSourceMatrixTM2.machineOutput (t := t N) (g N)
            (security N) (F N) x))) (clock.eval N)) := by
  have ha := bitLength_polynomiallyBounded hr hd hb
  have hcheck := gateBound_polynomiallyBounded hr hd ht hb
  have hi : PolynomiallyBounded
      (fun N => recoveryInputLength (g N) (security N) (t N) (r N)) := by
    exact polynomiallyBounded_add hL (polynomiallyBounded_add ha
      (polynomiallyBounded_add (polynomiallyBounded_mul ht hr) (polynomiallyBounded_const 1)))
  have ho : PolynomiallyBounded
      (fun N => SourceEncoding.bitLength (r N) (d N) (B N) + 1) :=
    polynomiallyBounded_add ha (polynomiallyBounded_const 1)
  have hg : PolynomiallyBounded
      (fun N => (recoveryCircuit (t := t N) (g N) (security N) (F N)).gates) := by
    apply polynomiallyBounded_of_le (g := fun N =>
      500 * (compiledInputLength (g N) (security N) + 1)^5 +
        4 * SourceEncoding.bitLength (r N) (d N) (B N) + 3 +
          gateBound (r N) (d N) (t N) (B N))
    · have hpow := NandMachineFamilyResources.polynomiallyBounded_pow
        (polynomiallyBounded_add hL (polynomiallyBounded_const 1)) 5
      exact polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
        (polynomiallyBounded_mul (polynomiallyBounded_const 500) hpow)
        (polynomiallyBounded_mul (polynomiallyBounded_const 4) ha))
        (polynomiallyBounded_const 3)) hcheck
    · exact fun N => FinalSourceMatrixTM2.recoveryCircuit_gates_le (g N) (security N) (F N)
  obtain ⟨clock, control, h⟩ := NandMachineFamilyResources.exists_polynomial_family_implementation
    (fun N => recoveryCircuit (t := t N) (g N) (security N) (F N)) hi hg ho
  refine ⟨clock, control, fun N => ⟨(h N).1, fun x => ?_⟩⟩
  simpa only [FinalSourceMatrixTM2.machineOutput_eq] using (h N).2 x

/-- The existing compiler's graph-wire bound derives the input-size premise. -/
theorem generated_recovery_family_implementation {s m r d t B F : Nat → Nat}
    (g : ∀ N, EvaluatorGraph (s N) (SourceEncoding.bitLength (r N) (d N) (B N)) (m N))
    (hgraph : PolynomiallyBounded m)
    (hr : PolynomiallyBounded r) (hd : PolynomiallyBounded d)
    (ht : PolynomiallyBounded t) (hb : PolynomiallyBounded (fun N => magnitudeWidth (B N))) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits
        (recoveryCircuit (t := t N) (g N) N (F N))).length ≤ control.eval N ∧
      ∀ x : Fin (recoveryInputLength (g N) N (t N) (r N)) → Bool,
        Nonempty (TM2OutputsInTime
          (NandTM2Framing.circuitMachine (recoveryCircuit (t := t N) (g N) N (F N)))
          (List.ofFn x)
          (some (List.ofFn (FinalSourceMatrixTM2.machineOutput (t := t N) (g N) N (F N) x)))
          (clock.eval N)) :=
  recovery_family_implementation g (compiledInputLength_polynomiallyBounded g hgraph) hr hd ht hb

end NuSeal.FinalSourceMatrixCircuit
