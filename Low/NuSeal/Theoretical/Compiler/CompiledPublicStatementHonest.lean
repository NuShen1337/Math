import Theoretical.Compiler.CompiledPublicStatement
import Theoretical.Recovery.CompiledSourceRecovery

/-! # Actual full honest generation at the fixed raw statement interface

Perfect point-iO functionality implies Fwd validity at every public tape. The
full honest law samples every raw planted point, all public compiler tape bits,
and all receiver tapes. Its supported samples carry valid witnesses with
probability one, without a good-event filter or rejection sampling.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.CompiledPublicStatementHonest
open Compiler FiniteRealLaw SourceEncoding
open CompiledPublicStatement

variable {s a m : Nat} (g : EvaluatorGraph s a m) (N repeatedPayload : Nat)

/-- Public generation has no point input; only actual Fwd uses the point. -/
noncomputable def recipe (pointCode : BinaryWord a → FiniteRealLaw (CompiledPublicData.Code s)) :
    HonestKeyGen.Recipe a (CompiledPublicData.length g N)
      (CompiledPublicData.Code s) (CompiledPublicData.Tape g N)
      (CompiledPublicData.Code s × CompiledPublicData.Tape g N) :=
  PublicSourceReduction.recipe pointCode (CompiledPublicData.publicData g N)
    (CompiledSourceRecovery.witness g N)

/-- This is the original public-data sampler, with all bits uniform. -/
theorem recipe_publicData (pointCode : BinaryWord a → FiniteRealLaw (CompiledPublicData.Code s))
    (code : CompiledPublicData.Code s) :
    (recipe g N pointCode).publicData code = uniform (CompiledPublicData.Tape g N) := rfl

/-- The public projection receives no planted-point argument. -/
theorem recipe_publish (pointCode : BinaryWord a → FiniteRealLaw (CompiledPublicData.Code s))
    (code : CompiledPublicData.Code s) (tape : CompiledPublicData.Tape g N) :
    (recipe g N pointCode).publish code tape = (code, tape) := rfl

/-- Retaining all choices converts nested bind/map into the exact joint law. -/
theorem fullLaw_eq_joint {ell len : Nat} {Code Data Pub RT : Type*}
    [Fintype Code] [Fintype Data] [Fintype Pub] [Fintype RT] [Nonempty RT]
    (R : HonestKeyGen.Recipe ell len Code Data Pub) :
    R.fullLaw (RT := RT) = (uniform (BinaryWord ell)).joint (fun p =>
      (R.pointCode p).joint (fun code => (R.publicData code).joint
        (fun _ => (uniform RT).iid len))) := by
  apply eq_of_expect_eq
  intro f
  simp only [HonestKeyGen.Recipe.fullLaw, expect_bind, expect_map, expect_joint]

/-- The actual full sampler never invents an unsupported point descriptor. -/
theorem fullLaw_pointCode_supported {ell len : Nat} {Code Data Pub RT : Type*}
    [Fintype Code] [Fintype Data] [Fintype Pub] [Fintype RT] [Nonempty RT]
    (R : HonestKeyGen.Recipe ell len Code Data Pub)
    (sample : BinaryWord ell × (Code × (Data × (Fin len → RT))))
    (hs : 0 < (R.fullLaw (RT := RT)).weight sample) :
    0 < (R.pointCode sample.1).weight sample.2.1 := by
  rw [fullLaw_eq_joint] at hs
  have hrest := joint_positive_conditional_weight _ _ sample.1 sample.2 hs
  exact joint_positive_first_weight _ _ sample.2.1 sample.2.2 hrest

variable {Instance Executable : Type*} {capacity : Nat}
    (sourceVerify : Instance → BinaryWord a → Bool)
    (compiler : SourcePaddedCompiler sourceVerify Executable capacity)
    (obfuscate : Executable → FiniteRealLaw (CompiledPublicData.Code s))
    (hcorrect : SourceIOCorrect compiler.run obfuscate (CompiledSourceRecovery.execute g))

include hcorrect

/-- Perfect functionality gives acceptance for every supported point code. -/
theorem pointCode_accepts (point : BinaryWord a) (code : CompiledPublicData.Code s)
    (hs : 0 < (obfuscate (compiler.compile (.point point))).weight code) :
    CompiledSourceRecovery.execute g code point = true := by
  rw [hcorrect _ _ hs, compiler.correct]
  exact pointVerifier_self point

/-- Every supported point code has a valid actual scalar Fwd on every tape. -/
theorem pointCode_Fwd_valid (point : BinaryWord a) (code : CompiledPublicData.Code s)
    (hs : 0 < (obfuscate (compiler.compile (.point point))).weight code)
    (tape : CompiledPublicData.Tape g N) :
    rawVerify g N repeatedPayload code tape
      (CompiledSourceRecovery.witness g N point code tape) = true := by
  rw [rawVerify_eq]
  exact CompiledSourceRecovery.witness_valid g N point code tape
    (pointCode_accepts g sourceVerify compiler obfuscate hcorrect point code hs)

/-- Every supported full honest sample carries a raw-valid Fwd witness. -/
theorem fullLaw_Fwd_valid {RT : Type*} [Fintype RT] [Nonempty RT]
    (sample : BinaryWord a × (CompiledPublicData.Code s ×
      (CompiledPublicData.Tape g N × (Fin (CompiledPublicData.length g N) → RT))))
    (hs : 0 < ((recipe g N (fun point => obfuscate (compiler.compile (.point point)))).fullLaw
      (RT := RT)).weight sample) :
    rawVerify g N repeatedPayload sample.2.1 sample.2.2.1
      (CompiledSourceRecovery.witness g N sample.1 sample.2.1 sample.2.2.1) = true := by
  have hc := fullLaw_pointCode_supported _ sample hs
  exact pointCode_Fwd_valid g N repeatedPayload sourceVerify compiler obfuscate hcorrect
    sample.1 sample.2.1 hc sample.2.2.1

/-- The typed checker agrees on the very same supported honest samples. -/
theorem fullLaw_typed_valid {RT : Type*} [Fintype RT] [Nonempty RT]
    (sample : BinaryWord a × (CompiledPublicData.Code s ×
      (CompiledPublicData.Tape g N × (Fin (CompiledPublicData.length g N) → RT))))
    (hs : 0 < ((recipe g N (fun point => obfuscate (compiler.compile (.point point)))).fullLaw
      (RT := RT)).weight sample) :
    CompiledPublicData.verify g N sample.2.1 sample.2.2.1
      (CompiledSourceRecovery.witness g N sample.1 sample.2.1 sample.2.2.1) = true := by
  rw [← rawVerify_eq g N 0]
  exact fullLaw_Fwd_valid g N 0 sourceVerify compiler obfuscate hcorrect sample hs

omit hcorrect in
/-- An event true at every positive-weight sample has full probability. -/
theorem prob_one_of_support {Ω : Type*} [Fintype Ω] (μ : FiniteRealLaw Ω)
    (P : Ω → Prop) (h : ∀ x, 0 < μ.weight x → P x) : μ.prob P = 1 := by
  apply le_antisymm (μ.prob_le_one P)
  have lower := μ.prob_mono_on_support (G := fun _ => True) (H := P)
    (fun x hx _ => h x hx)
  have ht : μ.prob (fun _ => True) = 1 := by
    unfold FiniteRealLaw.prob
    have hi : FiniteRealLaw.indicator (fun _ : Ω => True) = (fun _ => 1) := by
      funext x
      exact FiniteRealLaw.indicator_of_true trivial
    rw [hi, expect_const]
  rw [ht] at lower
  exact lower

/-- Full honest-generation validity is exactly one, with no event conditioning. -/
theorem fullLaw_valid_probability {RT : Type*} [Fintype RT] [Nonempty RT] :
    ((recipe g N (fun point => obfuscate (compiler.compile (.point point)))).fullLaw
      (RT := RT)).prob (fun sample =>
        rawVerify g N repeatedPayload sample.2.1 sample.2.2.1
          (CompiledSourceRecovery.witness g N sample.1 sample.2.1 sample.2.2.1) = true) = 1 := by
  apply prob_one_of_support
  intro sample hs
  exact fullLaw_Fwd_valid g N repeatedPayload sourceVerify compiler obfuscate hcorrect sample hs

omit hcorrect in
/-- The original padded source family has full honest raw-statement validity;
its padding and point semantics are supplied by the actual compiled program. -/
theorem original_fullLaw_valid_probability (N repeatedPayload : Nat) (hN : 16 ≤ N)
    {s m : Nat} (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    {RT : Type*} [Fintype RT] [Nonempty RT]
    (obfuscate : SourcePaddingCircuit.originalExecutable N hN →
      FiniteRealLaw (CompiledPublicData.Code s))
    (originalCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
      obfuscate (CompiledSourceRecovery.execute g)) :
    ((recipe g N (fun point => obfuscate
      ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))).fullLaw
      (RT := RT)).prob (fun sample =>
        rawVerify g N repeatedPayload sample.2.1 sample.2.2.1
          (CompiledSourceRecovery.witness g N sample.1 sample.2.1 sample.2.2.1) = true) = 1 :=
  fullLaw_valid_probability g N repeatedPayload (SourcePaddingCircuit.originalVerify N hN)
    (SourcePaddingCircuit.originalCompiler N hN) obfuscate originalCorrect

end NuSeal.CompiledPublicStatementHonest

#print axioms NuSeal.CompiledPublicStatementHonest.fullLaw_Fwd_valid
#print axioms NuSeal.CompiledPublicStatementHonest.fullLaw_valid_probability

#print axioms NuSeal.CompiledPublicStatementHonest.original_fullLaw_valid_probability
