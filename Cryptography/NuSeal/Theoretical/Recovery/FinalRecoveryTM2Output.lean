import Theoretical.Recovery.FinalRecoveryTM2Batch
import Theoretical.Transfer.FiniteMainOutput

/-! # Actual stopped bit output equals the original finite-main returned answer

The TM2 returns a presence flag and sign/magnitude bits. `readOriginal` gives
those same bits their original integer-witness meaning; the machine does not
call an integer oracle. Its NAND verifier already checks every row and norm.
-/
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalRecoveryTM2
open Compiler FinalRecoveryCircuit SourceEncoding SourceCircuitSemantics FiniteRealLaw
attribute [local irreducible] batchCircuit recoveryCircuit batchMachineOutput

theorem first_map {A B : Type*} (f : A → B) (verify : B → Bool) (xs : List A) :
    VerifiedSearch.first verify (xs.map f) =
      (VerifiedSearch.first (verify ∘ f) xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, VerifiedSearch.first, Function.comp_apply]
    by_cases h : verify (f x) = true <;> simp [h, ih]

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {Extra Key : Type*}

/-- Only existing public data and the extracted-witness input are copied. -/
def projectedTrial (trial : FiniteMain.Trial hN g (Extra := Extra) (Key := Key)) :
    RecoveryTrial g N :=
  (trial.2.2.1, trial.2.2.2.1.1, trial.2.2.2.2.2, trial.2.1)

/-- Standard interpretation of the emitted source sign/magnitude word. -/
def readOriginal (x : Fin (SourcePaddingCircuit.originalLength N hN) → Bool) :
    Fin (N ^ 2) → Fin 256 → Int :=
  decode (generatedSourceParameters N hN).radius (toBinaryWord x)

theorem readOriginal_projected (trial : FiniteMain.Trial hN g (Extra := Extra) (Key := Key)) :
    readOriginal hN (maskedCandidate g N (projectedTrial hN g trial)) =
      FiniteMain.decodeTrial hN g trial := by
  unfold readOriginal maskedCandidate projectedTrial FiniteMain.decodeTrial ConcretePublicModel.extract
  exact congrArg (decode (generatedSourceParameters N hN).radius)
    (toBinaryWord_bitToBool (CompiledSourceRecovery.extract g N trial.2.2.1
      trial.2.2.2.1.1 trial.2.2.2.2.2 + trial.2.1))

/-- Observer of one ordinary-input machine; both flag and candidate come from
its actual stopped output stack, including the real first-passing mux fold. -/
def returnedOriginal {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key)) :
    Option (Fin (N ^ 2) → Fin 256 → Int) :=
  (packetDecode (batchMachineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N R
    (batchInput (fun i => trialInput hN g source (projectedTrial hN g (trials i))) false))).map
      (readOriginal hN)

/-- No statistical or primitive assumption: exact first-answer equality on all
finite-main trial data, including zero trials, NO instances, and malformed witnesses. -/
theorem returnedOriginal_eq {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key)) :
    returnedOriginal hN g source trials = FiniteMain.sourceResult hN g source trials := by
  unfold returnedOriginal
  rw [batchMachineOutput_original, packetDecode_optionPacket]
  change (VerifiedSearch.first (FiniteMain.verifyAnswer hN source ∘ readOriginal hN)
    (List.ofFn (fun i => maskedCandidate g N (projectedTrial hN g (trials i))))).map _ = _
  rw [← first_map, List.map_ofFn]
  simp only [Function.comp_def, readOriginal_projected]
  rfl

/-- The genuinely returned output cannot forge an original witness. -/
theorem returnedOriginal_sound {R : Nat} (source : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key))
    (w : Fin (N ^ 2) → Fin 256 → Int) (hw : returnedOriginal hN g source trials = some w) :
    FiniteMain.verifyAnswer hN source w = true := by
  rw [returnedOriginal_eq] at hw
  exact FiniteMain.sourceResult_sound hN g source trials w hw

/-- Transfer the finite main theorem's exact success event to the stopped machine. -/
theorem returnedOriginal_probability [Fintype Extra] [Fintype Key] {R : Nat}
    (law : FiniteRealLaw (Fin R → FiniteMain.Trial hN g (Extra := Extra) (Key := Key)))
    (source : SourcePaddingCircuit.originalInstance N) :
    law.prob (fun trials => (returnedOriginal hN g source trials).isSome = true) =
      law.prob (fun trials => ∃ i,
        FiniteMain.verifyAnswer hN source (FiniteMain.decodeTrial hN g (trials i)) = true) := by
  simpa only [returnedOriginal_eq] using FiniteMain.sourceResult_probability hN g law source

end NuSeal.FinalRecoveryTM2
