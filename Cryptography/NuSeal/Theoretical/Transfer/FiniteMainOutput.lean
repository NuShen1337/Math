import Theoretical.Transfer.FiniteMain
import Theoretical.Transfer.VerifiedSearch

/-! # Concrete returned original witness

The kernel theorem's event is equivalent to this deterministic executable scan.
It cannot return a false witness, even on non-isolated trials or NO instances.
-/
namespace NuSeal.FiniteMain
open FiniteRealLaw

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    {Extra Key : Type*}

abbrev Trial := IsolationOutcome (SourcePaddingCircuit.originalLength N hN) ×
  (BinaryWord (SourcePaddingCircuit.originalLength N hN) ×
    PublicSourceReduction.Output (CompiledPublicData.Code s)
      (ConcretePublicModel.Data g N Extra) Key (CompiledPublicData.length g N))

noncomputable def decodeTrial (trial : Trial hN g (Extra := Extra) (Key := Key)) :
    Fin (N^2) → Fin 256 → Int :=
  SourceEncoding.decode (generatedSourceParameters N hN).radius
    (ConcretePublicModel.extract g N trial.2.2.1 trial.2.2.2.1 trial.2.2.2.2.2 + trial.2.1)

noncomputable def verifyAnswer (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (w : Fin (N^2) → Fin 256 → Int) : Bool :=
  finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
    (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix sourceInstance) w

/-- Scan in trial order, returning the first actually checked original answer. -/
noncomputable def sourceResult {R : Nat} (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → Trial hN g (Extra := Extra) (Key := Key)) :
    Option (Fin (N^2) → Fin 256 → Int) :=
  VerifiedSearch.fromTrials (decodeTrial hN g) (verifyAnswer hN sourceInstance) trials

theorem sourceResult_sound {R : Nat} (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (trials : Fin R → Trial hN g (Extra := Extra) (Key := Key))
    (w : Fin (N^2) → Fin 256 → Int) (hw : sourceResult hN g sourceInstance trials = some w) :
    verifyAnswer hN sourceInstance w = true :=
  VerifiedSearch.fromTrials_sound (decodeTrial hN g) (verifyAnswer hN sourceInstance) trials w hw

/-- NO instances never return a forged answer, regardless of all sampled data. -/
theorem sourceResult_no_false_positive {R : Nat} (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hno : ∀ w, verifyAnswer hN sourceInstance w = false)
    (trials : Fin R → Trial hN g (Extra := Extra) (Key := Key)) :
    sourceResult hN g sourceInstance trials = none := by
  cases he : sourceResult hN g sourceInstance trials with
  | none => rfl
  | some w =>
    have hw := sourceResult_sound hN g sourceInstance trials w he
    rw [hno w] at hw
    contradiction

/-- Direct probability identity to apply to the primitive-derived finite main
bound. Integer witness types need not have a Fintype instance. -/
theorem sourceResult_probability [Fintype Extra] [Fintype Key] {R : Nat}
    (law : FiniteRealLaw (Fin R → Trial hN g (Extra := Extra) (Key := Key)))
    (sourceInstance : SourcePaddingCircuit.originalInstance N) :
    law.prob (fun trials => (sourceResult hN g sourceInstance trials).isSome = true) =
      law.prob (fun trials => ∃ i, verifyAnswer hN sourceInstance (decodeTrial hN g (trials i)) = true) :=
  VerifiedSearch.returns_probability law (decodeTrial hN g) (verifyAnswer hN sourceInstance)

end NuSeal.FiniteMain
