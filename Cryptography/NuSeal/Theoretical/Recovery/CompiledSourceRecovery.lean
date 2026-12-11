import Theoretical.Compiler.CompiledPublicData

/-! # Source recovery with the actual Comp/Fwd/Ext data

The code format is the finite descriptor accepted by the supplied actual NAND
evaluator graph. This replaces the final every-answer callback by the proved
raw-tape scalar compiler and fixes all lengths before any descriptor is drawn.
-/
namespace NuSeal.CompiledSourceRecovery
open FiniteRealLaw Compiler SourceEncoding
open PublicSourceReduction

variable {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)

def execute (code : CompiledPublicData.Code s) (u : BinaryWord a) : Bool :=
  g.eval code (fun i => bitToBool (u i))

noncomputable def extract (code : CompiledPublicData.Code s) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) : BinaryWord a :=
  fun i => boolToBit (CompiledPublicData.extract g N code tape w i)

noncomputable def witness (point : BinaryWord a) (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) : CompiledPublicData.Witness g N :=
  CompiledPublicData.witness g N (fun i => bitToBool (point i)) code tape

/-- Fixed-length casts do not create a semantic extraction hypothesis. -/
theorem every_answer (code : CompiledPublicData.Code s) (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) (hw : CompiledPublicData.verify g N code tape w = true) :
    execute g code (extract g N code tape w) = true := by
  simpa only [execute, extract, bitToBool_boolToBit] using
    CompiledPublicData.every_answer g N code tape w hw

/-- Honest point acceptance gives actual encoded scalar Fwd validity. -/
theorem witness_valid (point : BinaryWord a) (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (hp : execute g code point = true) :
    CompiledPublicData.verify g N code tape (witness g N point code tape) = true :=
  CompiledPublicData.witness_valid g N (fun i => bitToBool (point i)) code tape hp

variable {Key RT Desc Cipher : Type*}
  [Fintype Key] [Fintype RT] [Nonempty RT] [Fintype Desc] [Fintype Cipher]
  {payloadLength : Nat}

/-- Every interface between scalar compiler and source recovery is now an
actual definition/proof. Security and complete-wrapper admissibility remain
explicit. The descriptor graph can be the concrete UniversalNand graph. -/
theorem original_source_recovery
    (N : Nat) (hN : 16 ≤ N) {s m : Nat}
    (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (obfuscate : SourcePaddingCircuit.originalExecutable N hN →
      FiniteRealLaw (CompiledPublicData.Code s))
    (first : Bool → RT → Key)
    (H : Public (CompiledPublicData.Code s) (CompiledPublicData.Tape g N) Key
      (CompiledPublicData.length g N) → FiniteRealLaw Desc)
    (E : Public (CompiledPublicData.Code s) (CompiledPublicData.Tape g N) Key
      (CompiledPublicData.length g N) × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Public (CompiledPublicData.Code s) (CompiledPublicData.Tape g N) Key
      (CompiledPublicData.length g N) × Desc → Fin (CompiledPublicData.length g N) → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (beta rho deltaSource epsilon0 : ℝ) (R : Nat)
    (allowedReceiver : Test Key → Prop)
    (allowedSourceIO : Test (CompiledPublicData.Code s) → Prop)
    (ha : 0 < a0) (hk : 0 < kappa)
    (hbeta : beta ≤ (orientedThreshold a0 payloadLength : ℝ) / 16)
    (hendpoints : PublicExtraction.CommonEndpoints E probes
      (fun p => CompiledPublicData.verify g N p.1.1 p.1.2) beta)
    (hreceiver : KernelComparison allowedReceiver rho
      ((uniform RT).map (first false)) ((uniform RT).map (first true)))
    (hio : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
      (SourcePaddingCircuit.originalCompiler N hN).size obfuscate allowedSourceIO deltaSource)
    (hcorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run obfuscate (execute g))
    (hReceiverAdmission : ∀ j : Fin (CompiledPublicData.length g N),
      allowedReceiver (((recipe
        (fun p => obfuscate ((SourcePaddingCircuit.originalCompiler N hN).compile (.point p)))
        (CompiledPublicData.publicData g N) (witness g N)).receiverExperiment first).challengeTest j
          (PublicExtraction.test H E probes (fun p => CompiledPublicData.verify g N p.1.1 p.1.2) a0 kappa)))
    (hSourceAdmission : allowedSourceIO
      (sourceIOTest (rebuild (CompiledPublicData.publicData g N) first H E probes a0 kappa)
        (test (fun p => CompiledPublicData.verify g N p.1.1 p.1.2))))
    (sourceInstance : SourcePaddingCircuit.originalInstance N)
    (hyes : ∃ w, SourcePaddingCircuit.originalVerify N hN sourceInstance w = true)
    (hepsilon : 0 < epsilon0)
    (hmass : epsilon0 ≤ (freshContext
      ((recipe
        (fun p => obfuscate ((SourcePaddingCircuit.originalCompiler N hN).compile (.point p)))
        (CompiledPublicData.publicData g N) (witness g N)).receiverExperiment first).realKeyLaw H).prob
          (PublicExtraction.Good E a0))
    (hnu : (1/2 : ℝ)^kappa ≤ 1/4)
    (hloss : (CompiledPublicData.length g N : ℝ)*rho + deltaSource ≤ epsilon0/4)
    (hR : 16 * (isolationMenuLength (SourcePaddingCircuit.originalLength N hN) : ℝ) / epsilon0 ≤ (R : ℝ)) :
    let source := fun hash mask => regenerateView
      (obfuscate ((SourcePaddingCircuit.originalCompiler N hN).compile (.source sourceInstance hash mask)))
      (rebuild (CompiledPublicData.publicData g N) first H E probes a0 kappa)
    2/3 < (((isolationLaw (SourcePaddingCircuit.originalLength N hN)).joint
      (fun hash => (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint (source hash))).iid R).prob
      (fun trials => ∃ i,
        finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
          (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix sourceInstance)
          (SourceEncoding.decode (generatedSourceParameters N hN).radius
            (extract g N (trials i).2.2.1 (trials i).2.2.2.1 (trials i).2.2.2.2.2 + (trials i).2.1)) = true) := by
  exact PublicSourceReduction.original_source_recovery N hN obfuscate (execute g)
    (CompiledPublicData.publicData g N) (witness g N) first H E probes
    (fun p => CompiledPublicData.verify g N p.1.1 p.1.2) (extract g N)
    a0 kappa beta rho deltaSource epsilon0 R allowedReceiver allowedSourceIO
    ha hk hbeta hendpoints hreceiver hio hcorrect
    (fun code tape _ w hw => every_answer g N code tape w hw)
    hReceiverAdmission hSourceAdmission sourceInstance hyes hepsilon hmass hnu hloss hR

end NuSeal.CompiledSourceRecovery
