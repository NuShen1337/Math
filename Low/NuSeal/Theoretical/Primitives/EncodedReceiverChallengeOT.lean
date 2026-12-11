import Theoretical.Primitives.EncodedReceiverChallengeQuantum
import Theoretical.Primitives.EncodedOTProgramsResources

/-! Runtime receiver-choice sites are realized by the actual accepted honest OT
first algorithm and its full fair tape, rather than an opaque law assumption. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallenge
open EncodedOracleDAG QuantumOracleBackend WrapperResources

/-- The receiver signature contains one actual code-backed honest algorithm. -/
def honestReceiverImplementation {r s keyWidth responseWidth : Nat}
    (p : EncodedOTPrograms.Programs r s keyWidth responseWidth) :
    Implementation (receiverSignature keyWidth) := fun _ => p.receiverQuantum

theorem honestReceiverImplementation_semantics {r s keyWidth responseWidth : Nat}
    (p : EncodedOTPrograms.Programs r s keyWidth responseWidth) (hcorrect : p.Correct) :
    QuantumOracleBackend.semantics (honestReceiverImplementation p) =
      receiverSemantics (p.toOT hcorrect) := by
  funext op args
  exact p.receiverQuantum_law hcorrect args

theorem honestReceiverImplementation_polynomialResource {r s keyWidth responseWidth : Nat → Nat}
    (p : ∀ N, EncodedOTPrograms.Programs (r N) (s N) (keyWidth N) (responseWidth N))
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded keyWidth)
    (hg : PolynomiallyBounded (fun N => (p N).firstCircuit.gates)) :
    PolynomiallyBounded (fun N => (honestReceiverImplementation (p N) ()).measuredResource) :=
  EncodedOTPrograms.Programs.receiverQuantum_polynomialFamily p hr hk hg

/-- Exact receiver challenge law with genuine first-algorithm quantum code. -/
theorem circuit_honestReceiver_challengeTest
    {pubWidth length keyWidth r s responseWidth : Nat} {ctxSig testSig : Signature}
    (p : EncodedOTPrograms.Programs r s keyWidth responseWidth) (hcorrect : p.Correct)
    (C : Circuit ctxSig 0 (pubWidth+length)) (ctxSem : Semantics ctxSig)
    (j : Fin length) (T : Circuit testSig (pubWidth+length*keyWidth) 1) (testSem : Semantics testSig)
    (challenge : Bits keyWidth) :
    ((circuit pubWidth length keyWidth C j T).eval
      (sumSemantics (sumSemantics ctxSem
        (QuantumOracleBackend.semantics (honestReceiverImplementation p))) testSem) challenge).map
          (fun out => out 0) =
      (experiment (p.toOT hcorrect) C ctxSem).challengeTest j (publicTest T testSem) challenge := by
  rw [honestReceiverImplementation_semantics p hcorrect]
  exact circuit_challengeTest (p.toOT hcorrect) C ctxSem j T testSem challenge

end NuSeal.EncodedReceiverChallenge
