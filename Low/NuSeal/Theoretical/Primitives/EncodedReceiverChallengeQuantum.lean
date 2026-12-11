import Theoretical.Primitives.EncodedReceiverChallengeTrace
import Theoretical.Circuits.QuantumOracleBackendFlatDAG
import Theoretical.Transfer.Quantum.QuantumOracleBackendCommon

/-! The actual complete receiver wrapper compiles to the measured flat quantum
class from its component programs. No assumed wrapped-distinguisher admissibility
or opaque context evaluator is used. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallenge
open EncodedOracleDAG WrapperResources QuantumOracleBackend

variable {pubWidth length keyWidth : Nat → Nat} {ctxSig testSig : Nat → Signature}
  (C : ∀ N, Circuit (ctxSig N) 0 (pubWidth N+length N))
  (j : ∀ N, Fin (length N))
  (T : ∀ N, Circuit (testSig N) (pubWidth N+length N*keyWidth N) 1)
  (ctxImpl : ∀ N, Implementation (ctxSig N))
  (receiverImpl : ∀ N, Implementation (receiverSignature (keyWidth N)))
  (testImpl : ∀ N, Implementation (testSig N))

/-- Exactly the disjoint primitive implementations used by the source graph. -/
def implementation (N : Nat) :=
  sumImplementation (sumImplementation (ctxImpl N) (receiverImpl N)) (testImpl N)

@[simp] theorem implementation_semantics (N : Nat) :
    QuantumOracleBackend.semantics (implementation ctxImpl receiverImpl testImpl N) =
      sumSemantics (sumSemantics (QuantumOracleBackend.semantics (ctxImpl N))
        (QuantumOracleBackend.semantics (receiverImpl N)))
        (QuantumOracleBackend.semantics (testImpl N)) := by
  simp only [implementation,semantics_sumImplementation]

/-- The measured primitive charge is exactly component context and T charges,
plus one genuine receiver primitive per witness coordinate. -/
theorem circuit_primitiveResource (N : Nat) :
    (circuit (pubWidth N) (length N) (keyWidth N) (C N) (j N) (T N)).program.oracleCost
      (fun op => (implementation ctxImpl receiverImpl testImpl N op).measuredResource) =
    ((C N).program.oracleCost (fun op => (ctxImpl N op).measuredResource)+
      length N*(receiverImpl N ()).measuredResource)+
        (T N).program.oracleCost (fun op => (testImpl N op).measuredResource) := by
  rw [circuit_oracleCost]
  rfl

variable (hlength : PolynomiallyBounded length) (hkey : PolynomiallyBounded keyWidth)
  (hCconst : PolynomiallyBounded (fun N => (C N).program.constants))
  (hCgate : PolynomiallyBounded (fun N => (C N).program.gates))
  (hCcall : PolynomiallyBounded (fun N => (C N).program.calls))
  (hTconst : PolynomiallyBounded (fun N => (T N).program.constants))
  (hTgate : PolynomiallyBounded (fun N => (T N).program.gates))
  (hTcall : PolynomiallyBounded (fun N => (T N).program.calls))
  (hCprimitive : PolynomiallyBounded (fun N =>
    (C N).program.oracleCost (fun op => (ctxImpl N op).measuredResource)))
  (hReceiver : PolynomiallyBounded (fun N => (receiverImpl N ()).measuredResource))
  (hTprimitive : PolynomiallyBounded (fun N =>
    (T N).program.oracleCost (fun op => (testImpl N op).measuredResource)))

include hlength hkey hCconst hCgate hCcall hTconst hTgate hTcall hCprimitive hReceiver hTprimitive in
/-- One actual flat gate-and-measurement program realizes each complete wrapper.
The only premises are measured bounds on the actual component syntax/programs. -/
theorem circuit_quantum_polynomialFamily :
    PolynomialFamily (fun N => flatCompile (implementation ctxImpl receiverImpl testImpl N)
      (circuit (pubWidth N) (length N) (keyWidth N) (C N) (j N) (T N))) := by
  apply flatCompiled_polynomialFamily
  · exact hkey
  · exact polynomiallyBounded_const 1
  · simpa only [circuit_constants] using polynomiallyBounded_add
      (polynomiallyBounded_add hCconst
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hlength)) hTconst
  · simpa only [circuit_gates] using polynomiallyBounded_add
      (polynomiallyBounded_add hCgate
        (polynomiallyBounded_mul (polynomiallyBounded_const 8) hkey)) hTgate
  · simpa only [circuit_calls] using polynomiallyBounded_add
      (polynomiallyBounded_add hCcall hlength) hTcall
  · simpa only [circuit_primitiveResource] using polynomiallyBounded_add
      (polynomiallyBounded_add hCprimitive (polynomiallyBounded_mul hlength hReceiver)) hTprimitive

include hlength hkey hCconst hCgate hCcall hTconst hTgate hTcall hCprimitive hReceiver hTprimitive in
/-- Derived law-class membership of the entire generated receiver distinguisher. -/
theorem circuit_quantum_admissible :
    NonuniformPolynomialLaw (fun N =>
      (circuit (pubWidth N) (length N) (keyWidth N) (C N) (j N) (T N)).eval
        (sumSemantics (sumSemantics (QuantumOracleBackend.semantics (ctxImpl N))
          (QuantumOracleBackend.semantics (receiverImpl N)))
          (QuantumOracleBackend.semantics (testImpl N)))) := by
  refine ⟨fun N => flatCompile (implementation ctxImpl receiverImpl testImpl N)
      (circuit (pubWidth N) (length N) (keyWidth N) (C N) (j N) (T N)),
    circuit_quantum_polynomialFamily C j T ctxImpl receiverImpl testImpl hlength hkey
      hCconst hCgate hCcall hTconst hTgate hTcall hCprimitive hReceiver hTprimitive, ?_⟩
  intro N x
  simpa only [implementation_semantics] using
    flatCompile_law (implementation ctxImpl receiverImpl testImpl N)
      (circuit (pubWidth N) (length N) (keyWidth N) (C N) (j N) (T N)) x

end NuSeal.EncodedReceiverChallenge
