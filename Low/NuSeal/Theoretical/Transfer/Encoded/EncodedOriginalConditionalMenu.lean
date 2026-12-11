import Theoretical.Primitives.EncodedOTSupportMenuSparse
import Theoretical.Transfer.Encoded.EncodedOriginalSecurityEnvelopes

set_option backward.isDefEq.respectTransparency false

/-! The actual-role support menu invokes receiver security at the native
primitive parameter. The receiver premise quantifies over all genuine finite
polynomial program families. The menu's admission and its kernel acceptance
identity are proved before that premise is applied. The external decision
Karp maps and their NAND resource bounds remain explicit assumptions. -/
noncomputable section
namespace NuSeal.EncodedOriginalConditionalMenu
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedOTSupportMenu
open EncodedOriginalSecurityEnvelopes

/-- Receiver security at native primitive indices, restricted only to the
protected-role collection of §10.4. No original-index family is substituted. -/
def nativeReceiverSecurity (kappa r k : Nat → Nat)
    (first : ∀ lam, Bool → Bits (r lam) → Bits (k lam)) : Prop :=
  ∀ program : QuantumOracleBackend.Family k (fun _ => 1),
    QuantumOracleBackend.PolynomialFamily program →
      NegligibleOnProtectedRoles kappa (fun lam =>
        ((uniform (Bits (r lam))).map (first lam false)).kernelAcceptance
            (programTest (program lam)) -
        ((uniform (Bits (r lam))).map (first lam true)).kernelAcceptance
            (programTest (program lam)))

/-- Exact native first-message kernel acceptance of the actual finite menu. -/
theorem compiledAcceptance_eq_kernel {count keyWidth : Nat}
    (inputWidth answerWidth : Fin count → Nat) {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : EncodedOTSupportMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (choice : Bool) :
    compiledAcceptance inputWidth answerWidth tapeLaw first impl reduce choice =
      (tapeLaw.map (first choice)).kernelAcceptance
        (programTest (compile inputWidth answerWidth impl reduce)) := by
  simp only [compiledAcceptance, kernelAcceptance_eq, expect_map, programTest,
    testAcceptance, prob_map, id_eq]

/-- The support-reduction gap is exactly the native receiver-security gap. -/
theorem compiledGap_eq_kernel {count keyWidth : Nat}
    (inputWidth answerWidth : Fin count → Nat) {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : EncodedOTSupportMenu.Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    compiledGap inputWidth answerWidth tapeLaw first impl reduce =
      (tapeLaw.map (first false)).kernelAcceptance
          (programTest (compile inputWidth answerWidth impl reduce)) -
      (tapeLaw.map (first true)).kernelAcceptance
          (programTest (compile inputWidth answerWidth impl reduce)) := by
  simp only [compiledGap, compiledAcceptance_eq_kernel]

/-- Protected-role decay already supplies the strict sender bound needed for
support separation after one finite cutoff. -/
theorem protectedRoles_eventually_lt_one (kappa : Nat → Nat) {rho : Nat → ℝ}
    (hrho : NegligibleOnProtectedRoles kappa rho) :
    ∃ cutoff, ∀ lam, lam ∈ actualRoleIndices kappa → cutoff ≤ lam → rho lam < 1 := by
  obtain ⟨cutoff, hcutoff⟩ := hrho 1
  refine ⟨max cutoff 1, ?_⟩
  intro lam hrole hlam
  have hb := hcutoff lam ((le_max_left _ _).trans hlam) hrole
  have hlam1 : (1 : ℝ) ≤ lam := by
    exact_mod_cast (le_max_right cutoff 1).trans hlam
  have hh : (1 : ℝ) / ((lam : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [pow_one] at hb
  have hr := le_abs_self (rho lam)
  linarith

/-- Admit the entire fixed actual menu from its source and NAND envelopes,
then invoke native-parameter security for that actual finite program family. -/
theorem actualMenu_gap_negligible_of_native_security
    (C d D Ag kg jg : Nat) (hC : 16 ≤ C) (kappa r k : Nat → Nat)
    (first : ∀ lam, Bool → Bits (r lam) → Bits (k lam))
    (source : ∀ M (hM : 16 ≤ M),
      QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM + 1))
    (reduce : ∀ lam i, NandArithmetic.Circuit (k lam) (actualInputWidth C d D lam i))
    (hkey : PolynomiallyBounded k)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (actualSize C d D lam i + 1)^kg * (lam + 1)^jg)
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16 ≤ M),
      (source M hM).measuredResource ≤ bound.eval M)
    (hreceiver : nativeReceiverSecurity kappa r k first) :
    NegligibleOnProtectedRoles kappa (fun lam =>
      compiledGap (actualInputWidth C d D lam) (actualAnswerWidth C d D lam hC)
        (uniform (Bits (r lam))) (first lam)
        (fun i => source _ (actualSize_ge_sixteen C d D lam hC i)) (reduce lam)) := by
  have hpoly := actual_source_compile_polynomialFamily C d D Ag kg jg hC
    source reduce hkey hreduce hsource
  have hsecurity := hreceiver _ hpoly
  simpa only [compiledGap_eq_kernel] using hsecurity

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
      QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM + 1))
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16 ≤ M),
      (source M hM).measuredResource ≤ bound.eval M)
    (hno : ∀ M (hM : 16 ≤ M), SolverNo hM (source M hM))
    (hyes : ∀ M (hM : 16 ≤ M), M ∈ G → SolverYes hM (source M hM))
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2^e)
    (hreceiver : nativeReceiverSecurity kappa r k (fun lam => (ot lam).toOT.first)) :
    G.Finite := by
  obtain ⟨senderCutoff, hsmall⟩ := protectedRoles_eventually_lt_one kappa hrho
  apply actualRole_sparse_source_exclusion C d D roleCutoff (max cutoff senderCutoff)
    hC hd hD kappa G hrole r k cap ST V ot allowed rho
    (fun lam hrole hlam => hsender lam hrole ((le_max_left _ _).trans hlam))
    (fun lam hrole hlam => hsmall lam hrole ((le_max_right _ _).trans hlam))
    hdecoder reduce
    (fun lam hlam => hcomplete lam ((le_max_left _ _).trans hlam))
    (fun lam hlam => hsound lam ((le_max_left _ _).trans hlam))
    source hno hyes hdyadic
  exact actualMenu_gap_negligible_of_native_security C d D Ag kg jg hC kappa r k
    (fun lam => (ot lam).toOT.first) source reduce hkey hreduce hsource hreceiver

end NuSeal.EncodedOriginalConditionalMenu

#print axioms NuSeal.EncodedOriginalConditionalMenu.nativeReceiverSecurity
#print axioms NuSeal.EncodedOriginalConditionalMenu.compiledAcceptance_eq_kernel
#print axioms NuSeal.EncodedOriginalConditionalMenu.compiledGap_eq_kernel
#print axioms NuSeal.EncodedOriginalConditionalMenu.protectedRoles_eventually_lt_one
#print axioms NuSeal.EncodedOriginalConditionalMenu.actualMenu_gap_negligible_of_native_security
#print axioms NuSeal.EncodedOriginalConditionalMenu.actualRole_sparse_source_exclusion_native
