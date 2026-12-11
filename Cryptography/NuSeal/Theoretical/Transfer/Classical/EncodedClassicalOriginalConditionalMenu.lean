import Theoretical.Transfer.Classical.EncodedClassicalOriginalMenuResources
import Theoretical.Transfer.Encoded.EncodedOriginalConditionalMenu

set_option backward.isDefEq.respectTransparency false

/-! Native classical receiver security applied to the actual full classical
support menu. Sparse exclusion reuses only the proved semantic menu law.
All tester resources are measured on genuine fair-tape NAND programs. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalConditionalMenu
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedOTSupportMenu
open EncodedClassicalOriginalSecurityEnvelopes

/-- Receiver security at native primitive indices, restricted only to the
protected-role collection of §10.4. No original-index family is substituted. -/
def nativeReceiverSecurity (kappa r k : Nat → Nat)
    (first : ∀ lam, Bool → Bits (r lam) → Bits (k lam)) : Prop :=
  ∀ program : ClassicalOracleBackend.Family k (fun _ => 1),
    ClassicalOracleBackend.PolynomialFamily program →
      NegligibleOnProtectedRoles kappa (fun lam =>
        ((uniform (Bits (r lam))).map (first lam false)).kernelAcceptance
            (programTest (program lam)) -
        ((uniform (Bits (r lam))).map (first lam true)).kernelAcceptance
            (programTest (program lam)))

/-- Admit the entire fixed actual menu from its source and NAND envelopes,
then invoke native-parameter security for that actual finite program family. -/
theorem actualMenu_gap_negligible_of_native_security
    (C d D Ag kg jg : Nat) (hC : 16 ≤ C) (kappa r k : Nat → Nat)
    (first : ∀ lam, Bool → Bits (r lam) → Bits (k lam))
    (source : ∀ M (hM : 16 ≤ M),
      ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM + 1))
    (reduce : ∀ lam i, NandArithmetic.Circuit (k lam) (actualInputWidth C d D lam i))
    (hkey : PolynomiallyBounded k)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (actualSize C d D lam i + 1)^kg * (lam + 1)^jg)
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16 ≤ M),
      (source M hM).measuredResource ≤ bound.eval M)
    (hreceiver : nativeReceiverSecurity kappa r k first) :
    NegligibleOnProtectedRoles kappa (fun lam =>
      EncodedOTSupportMenu.compiledGap (actualInputWidth C d D lam) (actualAnswerWidth C d D lam hC)
        (uniform (Bits (r lam))) (first lam)
        (fun i => QuantumOracleBackend.fromClassical
          (source _ (actualSize_ge_sixteen C d D lam hC i))) (reduce lam)) := by
  have hpoly := EncodedClassicalOriginalMenu.actual_source_compile_polynomialFamily C d D Ag kg jg hC
    source reduce hkey hreduce hsource
  have hsecurity := hreceiver _ hpoly
  have hc : NegligibleOnProtectedRoles kappa (fun lam =>
      EncodedClassicalOriginalMenu.compiledGap (actualInputWidth C d D lam)
        (actualAnswerWidth C d D lam hC) (uniform (Bits (r lam))) (first lam)
        (fun i => source _ (actualSize_ge_sixteen C d D lam hC i)) (reduce lam)) := by
    simpa only [EncodedClassicalOriginalMenu.compiledGap_eq_kernel] using hsecurity
  simp only [EncodedClassicalOriginalMenu.compiledGap_eq_quantum] at hc
  unfold EncodedClassicalOriginalMenu.toQuantum at hc
  exact hc

/-- Conditional sparse exclusion with native receiver security and explicit
external matrix-only decision maps. Source bounds are compiler obligations;
the original recovery instantiation discharges them from its event resources. -/
theorem actualRole_sparse_source_exclusion_native
    (C d D roleCutoff cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (kappa : Nat → Nat) (G : Set Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ kappa N ∧ kappa N ≤ N^D)
    (r k cap : Nat → Nat) (ST V : Nat → Type*)
    [∀ lam, Fintype (ST lam)] [∀ lam, Nonempty (ST lam)] [∀ lam, Fintype (V lam)]
    (ot : ∀ lam, CircuitOT (r lam) (k lam) (cap lam) (ST lam) (V lam))
    (allowed : ∀ lam, (V lam → Bool) → Prop) (rho : Nat → ℝ)
    (hsender : ∀ lam, lam ∈ actualRoleIndices kappa → cutoff ≤ lam →
      (ot lam).toOT.SenderBound (allowed lam) (rho lam))
    (hrho : NegligibleOnProtectedRoles kappa rho)
    (hdecoder : ∀ lam choice receiver, allowed lam ((ot lam).decode choice receiver))
    (reduce : ∀ lam i, NandArithmetic.Circuit (k lam) (actualInputWidth C d D lam i))
    (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i, MapComplete (ot lam).firstCircuit (reduce lam i))
    (hsound : ∀ lam, cutoff ≤ lam → ∀ i, MapSound (ot lam).firstCircuit (reduce lam i))
    (hkey : PolynomiallyBounded k)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (actualSize C d D lam i + 1)^kg * (lam + 1)^jg)
    (source : ∀ M (hM : 16 ≤ M),
      ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM + 1))
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16 ≤ M),
      (source M hM).measuredResource ≤ bound.eval M)
    (hno : ∀ M (hM : 16 ≤ M), SolverNo hM (QuantumOracleBackend.fromClassical (source M hM)))
    (hyes : ∀ M (hM : 16 ≤ M), M ∈ G → SolverYes hM (QuantumOracleBackend.fromClassical (source M hM)))
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2^e)
    (hreceiver : nativeReceiverSecurity kappa r k (fun lam => (ot lam).toOT.first)) :
    G.Finite := by
  obtain ⟨senderCutoff, hsmall⟩ := EncodedOriginalConditionalMenu.protectedRoles_eventually_lt_one kappa hrho
  apply actualRole_sparse_source_exclusion C d D roleCutoff (max cutoff senderCutoff)
    hC hd hD kappa G hrole r k cap ST V ot allowed rho
    (fun lam hrole hlam => hsender lam hrole ((le_max_left _ _).trans hlam))
    (fun lam hrole hlam => hsmall lam hrole ((le_max_right _ _).trans hlam))
    hdecoder reduce
    (fun lam hlam => hcomplete lam ((le_max_left _ _).trans hlam))
    (fun lam hlam => hsound lam ((le_max_left _ _).trans hlam))
    (fun M hM => QuantumOracleBackend.fromClassical (source M hM)) hno hyes hdyadic
  exact actualMenu_gap_negligible_of_native_security C d D Ag kg jg hC kappa r k
    (fun lam => (ot lam).toOT.first) source reduce hkey hreduce hsource hreceiver

end NuSeal.EncodedClassicalOriginalConditionalMenu

#print axioms NuSeal.EncodedClassicalOriginalConditionalMenu.nativeReceiverSecurity
#print axioms NuSeal.EncodedClassicalOriginalConditionalMenu.actualMenu_gap_negligible_of_native_security
#print axioms NuSeal.EncodedClassicalOriginalConditionalMenu.actualRole_sparse_source_exclusion_native
