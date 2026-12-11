import Theoretical.Transfer.Classical.EncodedClassicalOriginalAdmissionClass
import Theoretical.Transfer.NonuniformSecurityEnvelope
import Theoretical.Primitives.NonuniformStrongSenderEnvelope
import Theoretical.Transfer.SparseRoleCoverage

/-! Fixed-resource primitive security envelopes from actual nonuniform programs.
Every selected AllowedTest is converted to one polynomial family of genuine
finite gate programs before security is invoked. The supplied security premises
are over these actual program families, not arbitrary finite stochastic laws.
Every index below is the genuine primitive security parameter. Applying these
results along an original-parameter role κ(N) requires a separate role transfer;
no original N-indexed family is silently treated as a primitive-parameter family.
An admitted filler test is explicit data for completing selections at harmless
indices; the original compiled admissions provide such witnesses. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalSecurityEnvelopes
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedClassicalOriginalAdmission
set_option maxHeartbeats 1000000

/-- The observable Boolean test of one genuine finite classical program. -/
def programTest {width : Nat} (program : ClassicalOracleBackend.Primitive width 1) : Test (Bits width) :=
  fun challenge => (program.law challenge).map (fun output => output 0)

/-- An actual NAND constant uses one complete fair seed bit. -/
def fillerProgram (width : Nat) : ClassicalOracleBackend.Primitive width 1 where
  coins := 1
  circuit := (ClassicalOracleBackend.Gates.constant false).relabel (fun _ => Fin.last width)

/-- The filler has a derived complete physical execution bound. -/
theorem fillerProgram_polynomialFamily (width : Nat → Nat) (hwidth : PolynomiallyBounded width) :
    ClassicalOracleBackend.PolynomialFamily (fun lam => fillerProgram (width lam)) := by
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions
    (fun lam => fillerProgram (width lam)) hwidth (polynomiallyBounded_const 1)
    (polynomiallyBounded_const 1)
  simpa [fillerProgram, NandArithmetic.Circuit.gates_relabel,
    ClassicalOracleBackend.Gates.gates_constant, ClassicalOracleBackend.Gates.constantCost] using
    (polynomiallyBounded_const 3)

/-- The enlarged envelope preserves every original admitted test and includes
an actual filler at all indices, including the finite extension at small primitive parameters. -/
theorem envelope_with_filler (bound : Monomial) (width : Nat → Nat)
    (hwidth : PolynomiallyBounded width) :
    ∃ enlarged : Monomial, (∀ lam, bound.eval lam ≤ enlarged.eval lam) ∧
      ∀ lam, AllowedTest enlarged lam (width lam) (programTest (fillerProgram (width lam))) := by
  obtain ⟨filler, hfiller⟩ := fillerProgram_polynomialFamily width hwidth
  refine ⟨bound.add filler, ?_, ?_⟩
  · intro lam
    exact (Nat.le_add_right _ _).trans (bound.eval_add filler lam)
  · intro lam
    refine ⟨fillerProgram (width lam), ?_, fun _ => rfl⟩
    exact (hfiller lam).trans ((Nat.le_add_left _ _).trans (bound.eval_add filler lam))


theorem kernelGap_le_one {A : Type*} [Fintype A]
    (left right : FiniteRealLaw A) (test : Test A) :
    |left.kernelAcceptance test - right.kernelAcceptance test| ≤ 1 := by
  have hl0 := left.kernelAcceptance_nonneg test
  have hl1 := left.kernelAcceptance_le_one test
  have hr0 := right.kernelAcceptance_nonneg test
  have hr1 := right.kernelAcceptance_le_one test
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Shared bridge for receiver security and iO with nonuniform public advice.
The fixed bound precedes all contexts and all admitted tests. -/
theorem contextual_kernel_envelope
    {width : Nat → Nat} {Context : Nat → Type*}
    (bound : Monomial) (valid : ∀ lam, Context lam → Prop)
    (left right : ∀ lam, Context lam → FiniteRealLaw (Bits (width lam)))
    (baseContext : ∀ lam, Context lam) (hbaseContext : ∀ lam, valid lam (baseContext lam))
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : ∀ contexts : ∀ lam, Context lam, (∀ lam, valid lam (contexts lam)) →
      ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program →
          Negligible (fun lam =>
            (left lam (contexts lam)).kernelAcceptance (programTest (program lam)) -
            (right lam (contexts lam)).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ (∀ lam, 0 ≤ rho lam) ∧
      ∀ lam context, valid lam context →
        KernelComparison (AllowedTest bound lam (width lam)) (rho lam) (left lam context) (right lam context) := by
  let allowed : ∀ lam, (Context lam × Test (Bits (width lam))) → Prop :=
    fun lam data => valid lam data.1 ∧ AllowedTest bound lam (width lam) data.2
  let gap : ∀ lam, (Context lam × Test (Bits (width lam))) → ℝ :=
    fun lam data => (left lam data.1).kernelAcceptance data.2 - (right lam data.1).kernelAcceptance data.2
  have hselected : ∀ selected : ∀ lam, Context lam × Test (Bits (width lam)),
      (∀ lam, allowed lam (selected lam)) → Negligible (fun lam => gap lam (selected lam)) := by
    intro selected hselected
    obtain ⟨program, hpoly, hexact⟩ := allowedTest_family_programs bound
      (fun lam => (selected lam).2) (fun lam => (hselected lam).2)
    have heq : ∀ lam, programTest (program lam) = (selected lam).2 := fun lam => funext (hexact lam)
    have h := hsecurity (fun lam => (selected lam).1) (fun lam => (hselected lam).1) program hpoly
    simpa only [heq, gap] using h
  obtain ⟨rho, hnegligible, hnonneg, hbound⟩ :=
    NonuniformSecurityEnvelope.exists_negligible_uniform_envelope allowed gap
      (fun lam => (baseContext lam, baseTest lam))
      (fun lam => ⟨hbaseContext lam, hbaseTest lam⟩)
      (fun lam data _ => kernelGap_le_one (left lam data.1) (right lam data.1) data.2) hselected
  exact ⟨rho, hnegligible, hnonneg, fun lam context hcontext test htest =>
    hbound lam (context, test) ⟨hcontext, htest⟩⟩

/-- Applied to the two honest first-message laws, this gives precisely the
uniform receiver KernelComparison used in the original reduction. -/
theorem receiver_kernel_envelope
    {width : Nat → Nat} (bound : Monomial)
    (left right : ∀ lam, FiniteRealLaw (Bits (width lam)))
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
      ClassicalOracleBackend.PolynomialFamily program → Negligible (fun lam =>
        (left lam).kernelAcceptance (programTest (program lam)) -
        (right lam).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ (∀ lam, 0 ≤ rho lam) ∧
      ∀ lam, KernelComparison (AllowedTest bound lam (width lam)) (rho lam) (left lam) (right lam) := by
  obtain ⟨rho, hnegligible, hnonneg, hbound⟩ := contextual_kernel_envelope
    (Context := fun _ => Unit) bound (fun _ _ => True) (fun lam _ => left lam) (fun lam _ => right lam)
    (fun _ => ()) (fun _ => True.intro) baseTest hbaseTest (fun _ _ => hsecurity)
  exact ⟨rho, hnegligible, hnonneg, fun lam => hbound lam () True.intro⟩

/-- Equal-size, equal-function iO comparisons share one negligible sequence.
Instantiating run with the original source evaluator gives SourceIOBound;
instantiating it with GarblingCircuit.runBits gives the original NandIOBound. -/
theorem equalFunctionIO_envelope
    {width : Nat → Nat} {Executable Input Output : Nat → Type*}
    (bound : Monomial) (run : ∀ lam, Executable lam → Input lam → Output lam)
    (size : ∀ lam, Executable lam → Nat)
    (sizeBound : Monomial) (hsize : ∀ lam executable, size lam executable ≤ sizeBound.eval lam)
    (obfuscate : ∀ lam, Executable lam → FiniteRealLaw (Bits (width lam)))
    (baseProgram : ∀ lam, Executable lam)
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : ∀ left right : ∀ lam, Executable lam,
      PolynomiallyBounded (fun lam => size lam (left lam)) →
      PolynomiallyBounded (fun lam => size lam (right lam)) →
      (∀ lam, size lam (left lam) = size lam (right lam)) →
      (∀ lam, run lam (left lam) = run lam (right lam)) →
      ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program → Negligible (fun lam =>
          (obfuscate lam (left lam)).kernelAcceptance (programTest (program lam)) -
          (obfuscate lam (right lam)).kernelAcceptance (programTest (program lam)))) :
    ∃ delta : Nat → ℝ, Negligible delta ∧ (∀ lam, 0 ≤ delta lam) ∧
      ∀ lam left right, size lam left = size lam right → run lam left = run lam right →
        KernelComparison (AllowedTest bound lam (width lam)) (delta lam)
          (obfuscate lam left) (obfuscate lam right) := by
  obtain ⟨delta, hnegligible, hnonneg, hbound⟩ := contextual_kernel_envelope bound
    (fun lam (pair : Executable lam × Executable lam) =>
      size lam pair.1 = size lam pair.2 ∧ run lam pair.1 = run lam pair.2)
    (fun lam pair => obfuscate lam pair.1) (fun lam pair => obfuscate lam pair.2)
    (fun lam => (baseProgram lam, baseProgram lam)) (fun _ => ⟨rfl, rfl⟩) baseTest hbaseTest
    (fun contexts hcontexts => hsecurity (fun lam => (contexts lam).1) (fun lam => (contexts lam).2)
      ⟨sizeBound, fun lam => hsize lam (contexts lam).1⟩
      ⟨sizeBound, fun lam => hsize lam (contexts lam).2⟩
      (fun lam => (hcontexts lam).1) (fun lam => (hcontexts lam).2))
  exact ⟨delta, hnegligible, hnonneg, fun lam left right hs hr => hbound lam (left, right) ⟨hs, hr⟩⟩

/-- Strong sender security retains the original order: every key family,
one slot family, then every payload pair and actual polynomial tester family.
The conclusion is the original SenderKernelBound, with a fixed negligible
sequence. Additional classical context is already permitted in tester advice. -/
theorem strongSender_kernel_envelope
    {width keyWidth : Nat → Nat} {RT ST : Nat → Type*}
    [∀ lam, Fintype (ST lam)] [∀ lam, Nonempty (ST lam)]
    (bound : Monomial) (hkeyWidth : PolynomiallyBounded keyWidth)
    (ot : ∀ lam, TwoMessageOT (RT lam) (ST lam) (Bits (keyWidth lam)) (Bits (width lam)))
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : PolynomiallyBounded keyWidth →
      ∀ keys : ∀ lam, Bits (keyWidth lam), ∃ slots : Nat → Bool,
      ∀ payload payload' : Nat → Bool → Bool,
        (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
        ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
          ClassicalOracleBackend.PolynomialFamily program → Negligible (fun lam =>
            ((ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance (programTest (program lam)) -
            ((ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ (∀ lam, 0 ≤ rho lam) ∧
      ∀ lam, (ot lam).SenderKernelBound (AllowedTest bound lam (width lam)) (rho lam) := by
  let Context := fun lam => (Bool → Bool) × (Bool → Bool) × Test (Bits (width lam))
  let allowed : ∀ lam, Bits (keyWidth lam) → Bool → Context lam → Prop :=
    fun lam _ bit ctx => ctx.1 bit = ctx.2.1 bit ∧ AllowedTest bound lam (width lam) ctx.2.2
  let gap : ∀ lam, Bits (keyWidth lam) → Context lam → ℝ :=
    fun lam key ctx => ((ot lam).senderLaw key ctx.1).kernelAcceptance ctx.2.2 -
      ((ot lam).senderLaw key ctx.2.1).kernelAcceptance ctx.2.2
  have hstrong : NonuniformStrongSenderEnvelope.StrongNonuniformSecurity allowed gap := by
    intro keys
    obtain ⟨slots, hslots⟩ := hsecurity hkeyWidth keys
    refine ⟨slots, ?_⟩
    intro contexts hcontexts
    obtain ⟨program, hpoly, hexact⟩ := allowedTest_family_programs bound
      (fun lam => (contexts lam).2.2) (fun lam => (hcontexts lam).2)
    have heq : ∀ lam, programTest (program lam) = (contexts lam).2.2 := fun lam => funext (hexact lam)
    have h := hslots (fun lam => (contexts lam).1) (fun lam => (contexts lam).2.1)
      (fun lam => (hcontexts lam).1) program hpoly
    simpa only [heq, gap] using h
  obtain ⟨rho, hnegligible, hnonneg, hbound⟩ :=
    NonuniformStrongSenderEnvelope.exists_negligible_uniform_envelope allowed gap
      (fun _ _ => false)
      (fun lam _ _ => ((fun _ => false), (fun _ => false), baseTest lam))
      (fun lam _ _ => ⟨rfl, hbaseTest lam⟩)
      (fun lam key _ ctx _ => kernelGap_le_one ((ot lam).senderLaw key ctx.1)
        ((ot lam).senderLaw key ctx.2.1) ctx.2.2) hstrong
  refine ⟨rho, hnegligible, hnonneg, ?_⟩
  intro lam key
  obtain ⟨slot, hslot⟩ := hbound lam key
  exact ⟨slot, fun payload payload' hequal test htest => hslot (payload, payload', test) ⟨hequal, htest⟩⟩

/-- Promote an original wrapper's bound to its genuine primitive security
parameter. This pointwise step does not assert reindexing of a security premise. -/
theorem allowedTest_role {originalIndex primitiveIndex width : Nat} (bound : Monomial)
    {test : Test (Bits width)} (hrole : originalIndex ≤ primitiveIndex)
    (hadmitted : AllowedTest bound originalIndex width test) :
    AllowedTest bound primitiveIndex width test := by
  obtain ⟨program, hprogram, hexact⟩ := hadmitted
  exact ⟨program, hprogram.trans (bound.eval_mono hrole), hexact⟩


/-- A proof-only mask. No circuit or program decides membership in protected
roles; outside those roles the mathematical advantage is replaced by zero. -/
def protectedGap (kappa : Nat → Nat) (gap : Nat → ℝ) (lam : Nat) : ℝ := by
  classical
  exact if lam ∈ actualRoleIndices kappa then gap lam else 0

theorem protectedGap_negligible (kappa : Nat → Nat) {gap : Nat → ℝ}
    (hsecurity : NegligibleOnProtectedRoles kappa gap) : Negligible (protectedGap kappa gap) := by
  classical
  intro exponent
  obtain ⟨cutoff, hcutoff⟩ := hsecurity exponent
  refine ⟨cutoff, fun lam hlam => ?_⟩
  by_cases hrole : lam ∈ actualRoleIndices kappa
  · simpa only [protectedGap, ite_eq_left hrole] using hcutoff lam hlam hrole
  · simp only [protectedGap, ite_eq_right hrole, abs_zero]
    positivity


/-- Contextual comparisons under §10.4 protected-role security only. -/
theorem contextual_kernel_envelope_protected (kappa : Nat → Nat)
    {width : Nat → Nat} {Context : Nat → Type*}
    (bound : Monomial) (valid : ∀ lam, Context lam → Prop)
    (left right : ∀ lam, Context lam → FiniteRealLaw (Bits (width lam)))
    (baseContext : ∀ lam, Context lam) (hbaseContext : ∀ lam, valid lam (baseContext lam))
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : ∀ contexts : ∀ lam, Context lam, (∀ lam, valid lam (contexts lam)) →
      ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program →
          NegligibleOnProtectedRoles kappa (fun lam =>
            (left lam (contexts lam)).kernelAcceptance (programTest (program lam)) -
            (right lam (contexts lam)).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ (∀ lam, 0 ≤ rho lam) ∧
      ∀ lam, lam ∈ actualRoleIndices kappa → ∀ context, valid lam context →
        KernelComparison (AllowedTest bound lam (width lam)) (rho lam) (left lam context) (right lam context) := by
  classical
  let allowed : ∀ lam, (Context lam × Test (Bits (width lam))) → Prop :=
    fun lam data => valid lam data.1 ∧ AllowedTest bound lam (width lam) data.2
  let gap : ∀ lam, (Context lam × Test (Bits (width lam))) → ℝ :=
    fun lam data => if lam ∈ actualRoleIndices kappa then
      (left lam data.1).kernelAcceptance data.2 - (right lam data.1).kernelAcceptance data.2 else 0
  have hselected : ∀ selected : ∀ lam, Context lam × Test (Bits (width lam)),
      (∀ lam, allowed lam (selected lam)) → Negligible (fun lam => gap lam (selected lam)) := by
    intro selected hselected
    obtain ⟨program, hpoly, hexact⟩ := allowedTest_family_programs bound
      (fun lam => (selected lam).2) (fun lam => (hselected lam).2)
    have heq : ∀ lam, programTest (program lam) = (selected lam).2 := fun lam => funext (hexact lam)
    have h := protectedGap_negligible kappa
      (hsecurity (fun lam => (selected lam).1) (fun lam => (hselected lam).1) program hpoly)
    unfold protectedGap at h
    simpa only [heq, gap] using h
  obtain ⟨rho, hnegligible, hnonneg, hbound⟩ :=
    NonuniformSecurityEnvelope.exists_negligible_uniform_envelope allowed gap
      (fun lam => (baseContext lam, baseTest lam))
      (fun lam => ⟨hbaseContext lam, hbaseTest lam⟩)
      (fun lam data _ => by
        by_cases hrole : lam ∈ actualRoleIndices kappa
        · simpa only [gap, ite_eq_left hrole] using kernelGap_le_one (left lam data.1) (right lam data.1) data.2
        · simp only [gap, ite_eq_right hrole, abs_zero]; norm_num) hselected
  refine ⟨rho, hnegligible, hnonneg, fun lam hrole context hcontext test htest => ?_⟩
  simpa only [gap, ite_eq_left hrole] using hbound lam (context, test) ⟨hcontext, htest⟩

/-- Receiver comparisons under §10.4 protected-role security only. -/
theorem receiver_kernel_envelope_protected (kappa : Nat → Nat)
    {width : Nat → Nat} (bound : Monomial)
    (left right : ∀ lam, FiniteRealLaw (Bits (width lam)))
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
      ClassicalOracleBackend.PolynomialFamily program → NegligibleOnProtectedRoles kappa (fun lam =>
        (left lam).kernelAcceptance (programTest (program lam)) -
        (right lam).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ (∀ lam, 0 ≤ rho lam) ∧
      ∀ lam, lam ∈ actualRoleIndices kappa → KernelComparison (AllowedTest bound lam (width lam)) (rho lam) (left lam) (right lam) := by
  obtain ⟨rho, hnegligible, hnonneg, hbound⟩ := contextual_kernel_envelope_protected kappa
    (Context := fun _ => Unit) bound (fun _ _ => True) (fun lam _ => left lam) (fun lam _ => right lam)
    (fun _ => ()) (fun _ => True.intro) baseTest hbaseTest (fun _ _ => hsecurity)
  exact ⟨rho, hnegligible, hnonneg, fun lam hrole => hbound lam hrole () True.intro⟩

/-- Equal-function iO under §10.4 protected-role security only. -/
theorem equalFunctionIO_envelope_protected (kappa : Nat → Nat)
    {width : Nat → Nat} {Executable Input Output : Nat → Type*}
    (bound : Monomial) (run : ∀ lam, Executable lam → Input lam → Output lam)
    (size : ∀ lam, Executable lam → Nat)
    (sizeBound : Monomial) (hsize : ∀ lam executable, size lam executable ≤ sizeBound.eval lam)
    (obfuscate : ∀ lam, Executable lam → FiniteRealLaw (Bits (width lam)))
    (baseProgram : ∀ lam, Executable lam)
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : ∀ left right : ∀ lam, Executable lam,
      PolynomiallyBounded (fun lam => size lam (left lam)) →
      PolynomiallyBounded (fun lam => size lam (right lam)) →
      (∀ lam, size lam (left lam) = size lam (right lam)) →
      (∀ lam, run lam (left lam) = run lam (right lam)) →
      ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
        ClassicalOracleBackend.PolynomialFamily program → NegligibleOnProtectedRoles kappa (fun lam =>
          (obfuscate lam (left lam)).kernelAcceptance (programTest (program lam)) -
          (obfuscate lam (right lam)).kernelAcceptance (programTest (program lam)))) :
    ∃ delta : Nat → ℝ, Negligible delta ∧ (∀ lam, 0 ≤ delta lam) ∧
      ∀ lam, lam ∈ actualRoleIndices kappa → ∀ left right, size lam left = size lam right → run lam left = run lam right →
        KernelComparison (AllowedTest bound lam (width lam)) (delta lam)
          (obfuscate lam left) (obfuscate lam right) := by
  obtain ⟨delta, hnegligible, hnonneg, hbound⟩ := contextual_kernel_envelope_protected kappa bound
    (fun lam (pair : Executable lam × Executable lam) =>
      size lam pair.1 = size lam pair.2 ∧ run lam pair.1 = run lam pair.2)
    (fun lam pair => obfuscate lam pair.1) (fun lam pair => obfuscate lam pair.2)
    (fun lam => (baseProgram lam, baseProgram lam)) (fun _ => ⟨rfl, rfl⟩) baseTest hbaseTest
    (fun contexts hcontexts => hsecurity (fun lam => (contexts lam).1) (fun lam => (contexts lam).2)
      ⟨sizeBound, fun lam => hsize lam (contexts lam).1⟩
      ⟨sizeBound, fun lam => hsize lam (contexts lam).2⟩
      (fun lam => (hcontexts lam).1) (fun lam => (hcontexts lam).2))
  exact ⟨delta, hnegligible, hnonneg, fun lam hrole left right hs hr => hbound lam hrole (left, right) ⟨hs, hr⟩⟩

/-- Strong sender comparisons restricted to protected roles, with the same
key-family/slot-family/context-family order as the unrestricted theorem. -/
theorem strongSender_kernel_envelope_protected (kappa : Nat → Nat)
    {width keyWidth : Nat → Nat} {RT ST : Nat → Type*}
    [∀ lam, Fintype (ST lam)] [∀ lam, Nonempty (ST lam)]
    (bound : Monomial) (hkeyWidth : PolynomiallyBounded keyWidth)
    (ot : ∀ lam, TwoMessageOT (RT lam) (ST lam) (Bits (keyWidth lam)) (Bits (width lam)))
    (baseTest : ∀ lam, Test (Bits (width lam)))
    (hbaseTest : ∀ lam, AllowedTest bound lam (width lam) (baseTest lam))
    (hsecurity : PolynomiallyBounded keyWidth →
      ∀ keys : ∀ lam, Bits (keyWidth lam), ∃ slots : Nat → Bool,
      ∀ payload payload' : Nat → Bool → Bool,
        (∀ lam, payload lam (slots lam) = payload' lam (slots lam)) →
        ∀ program : ClassicalOracleBackend.Family width (fun _ => 1),
          ClassicalOracleBackend.PolynomialFamily program → NegligibleOnProtectedRoles kappa (fun lam =>
            ((ot lam).senderLaw (keys lam) (payload lam)).kernelAcceptance (programTest (program lam)) -
            ((ot lam).senderLaw (keys lam) (payload' lam)).kernelAcceptance (programTest (program lam)))) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ (∀ lam, 0 ≤ rho lam) ∧
      ∀ lam, lam ∈ actualRoleIndices kappa → (ot lam).SenderKernelBound (AllowedTest bound lam (width lam)) (rho lam) := by
  classical
  let Context := fun lam => (Bool → Bool) × (Bool → Bool) × Test (Bits (width lam))
  let allowed : ∀ lam, Bits (keyWidth lam) → Bool → Context lam → Prop :=
    fun lam _ bit ctx => ctx.1 bit = ctx.2.1 bit ∧ AllowedTest bound lam (width lam) ctx.2.2
  let gap : ∀ lam, Bits (keyWidth lam) → Context lam → ℝ :=
    fun lam key ctx => if lam ∈ actualRoleIndices kappa then
      ((ot lam).senderLaw key ctx.1).kernelAcceptance ctx.2.2 -
      ((ot lam).senderLaw key ctx.2.1).kernelAcceptance ctx.2.2 else 0
  have hstrong : NonuniformStrongSenderEnvelope.StrongNonuniformSecurity allowed gap := by
    intro keys
    obtain ⟨slots, hslots⟩ := hsecurity hkeyWidth keys
    refine ⟨slots, ?_⟩
    intro contexts hcontexts
    obtain ⟨program, hpoly, hexact⟩ := allowedTest_family_programs bound
      (fun lam => (contexts lam).2.2) (fun lam => (hcontexts lam).2)
    have heq : ∀ lam, programTest (program lam) = (contexts lam).2.2 := fun lam => funext (hexact lam)
    have h := protectedGap_negligible kappa
      (hslots (fun lam => (contexts lam).1) (fun lam => (contexts lam).2.1)
        (fun lam => (hcontexts lam).1) program hpoly)
    unfold protectedGap at h
    simpa only [heq, gap] using h
  obtain ⟨rho, hnegligible, hnonneg, hbound⟩ :=
    NonuniformStrongSenderEnvelope.exists_negligible_uniform_envelope allowed gap
      (fun _ _ => false)
      (fun lam _ _ => ((fun _ => false), (fun _ => false), baseTest lam))
      (fun lam _ _ => ⟨rfl, hbaseTest lam⟩)
      (fun lam key _ ctx _ => by
        by_cases hrole : lam ∈ actualRoleIndices kappa
        · simpa only [gap, ite_eq_left hrole] using kernelGap_le_one ((ot lam).senderLaw key ctx.1)
            ((ot lam).senderLaw key ctx.2.1) ctx.2.2
        · simp only [gap, ite_eq_right hrole, abs_zero]; norm_num) hstrong
  refine ⟨rho, hnegligible, hnonneg, ?_⟩
  intro lam hrole key
  obtain ⟨slot, hslot⟩ := hbound lam key
  refine ⟨slot, fun payload payload' hequal test htest => ?_⟩
  simpa only [gap, ite_eq_left hrole] using hslot (payload, payload', test) ⟨hequal, htest⟩

end NuSeal.EncodedClassicalOriginalSecurityEnvelopes

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.programTest
#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.kernelGap_le_one
#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.contextual_kernel_envelope
#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.receiver_kernel_envelope
#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.equalFunctionIO_envelope
#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.strongSender_kernel_envelope

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.fillerProgram
#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.fillerProgram_polynomialFamily
#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.envelope_with_filler

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.allowedTest_role

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.protectedGap

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.protectedGap_negligible

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.contextual_kernel_envelope_protected

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.receiver_kernel_envelope_protected

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.equalFunctionIO_envelope_protected

#print axioms NuSeal.EncodedClassicalOriginalSecurityEnvelopes.strongSender_kernel_envelope_protected
