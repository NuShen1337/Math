import Theoretical.Transfer.Encoded.EncodedOriginalSearchComplete

/-! Finite direct-search recovery observes the actual full program's classical
returned packet. Only the genuine primitive comparisons and their test-class
admissions remain explicit here; no search advantage is assumed as security. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalSearchMain
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits
open EncodedOriginalSearchReduction

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {outerRT outerST keyWidth responseWidth : Nat}
  (ot : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (search : EncodedOriginalSearchPublicT.Searcher g N keyWidth)
  (source : EncodedOriginalSearchSource.SourcePrimitive hN (s := s)) (hcorrect : ot.Correct)

theorem actual_program_returns_checked_answer
    (allowedReceiver : Test (Bits keyWidth) → Prop) (allowedSource : Test (Bits s) → Prop)
    (rho delta : ℝ)
    (hreceiver : KernelComparison allowedReceiver rho
      ((uniform (Bits outerRT)).map ((ot.toOT hcorrect).first false))
      ((uniform (Bits outerRT)).map ((ot.toOT hcorrect).first true)))
    (hio : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size
      (EncodedOriginalSearchSource.typedSourceIO hN source) allowedSource delta)
    (hSourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      (EncodedOriginalSearchSource.typedSourceIO hN source) (CompiledSourceRecovery.execute g))
    (hReceiverAdmission : ∀ j : Fin (CompiledPublicData.length g N), allowedReceiver
      (((recipe hN g (EncodedOriginalSearchSource.typedSourceIO hN source)).receiverExperiment
        (ot.toOT hcorrect).first).challengeTest j (EncodedOriginalSearchPublicT.test g N keyWidth search.law)))
    (hSourceAdmission : allowedSource (sourceIOTest
      (rebuild hN g (ot.toOT hcorrect).first search.law)
      (PublicSourceReduction.test (ConcretePublicModel.verify g N))))
    (epsilon0 : ℚ) (hepsilon : 0<epsilon0)
    (hsearch : (epsilon0 : ℝ) ≤ success hN g (EncodedOriginalSearchSource.typedSourceIO hN source)
      (ot.toOT hcorrect).first search.law)
    (hloss : (CompiledPublicData.length g N : ℝ)*rho + delta ≤ (epsilon0 : ℝ)/4)
    (a : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN a w = true) :
    2/3 < ((EncodedOriginalSearchComplete.compile hN g ot search source
      (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0)).law
        (EncodedOriginalSearchTrials.matrixBits a)).prob
          (fun packet => (EncodedOriginalSearchComplete.readAnswer hN packet).isSome = true) := by
  rw [EncodedOriginalSearchComplete.compile_returned_law hN g ot search source hcorrect
    (FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN) epsilon0) a
    (fun answer => answer.isSome = true)]
  exact repeated_returns hN g (EncodedOriginalSearchSource.typedSourceIO hN source)
    (ot.toOT hcorrect).first search.law allowedReceiver allowedSource rho delta
    hreceiver hio hSourceCorrect hReceiverAdmission hSourceAdmission epsilon0 hepsilon hsearch hloss a hyes

end NuSeal.EncodedOriginalSearchMain

#print axioms NuSeal.EncodedOriginalSearchMain.actual_program_returns_checked_answer
