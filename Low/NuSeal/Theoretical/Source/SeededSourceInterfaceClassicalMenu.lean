import Theoretical.Source.SeededSourceInterfaceMenu

/-! Classical seeded-menu sparse exclusion uses genuine measured classical
programs and only classical primitive security. Quantum inclusion identifies
finite laws and does not introduce a quantum-security premise. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.Exploration.SeededSourceInterfaceClassicalMenu
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedOTSupportMenu
open EncodedClassicalOriginalSecurityEnvelopes

theorem actualMenu_gap_negligible_of_native_security
    (C d D Ag kg jg : Nat) (hC : 16 ≤ C) (kappa r k : Nat → Nat)
    (first : ∀ lam, Bool → Bits (r lam) → Bits (k lam))
    (source : ∀ M (hM : 16 ≤ M),
      ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM + 1))
    (reduce : ∀ lam i, NandArithmetic.Circuit (k lam+1) (actualInputWidth C d D lam i))
    (hkey : PolynomiallyBounded k)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag * (actualSize C d D lam i + 1)^kg * (lam + 1)^jg)
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16 ≤ M),
      (source M hM).measuredResource ≤ bound.eval M)
    (hreceiver : EncodedClassicalOriginalConditionalMenu.nativeReceiverSecurity kappa r k first) :
    NegligibleOnProtectedRoles kappa (fun lam =>
      SeededSourceInterfaceMenu.gap (actualSize C d D lam) (actualSize_ge_sixteen C d D lam hC)
        (uniform (Bits (r lam))) (first lam)
        (fun i => QuantumOracleBackend.fromClassical
          (source _ (actualSize_ge_sixteen C d D lam hC i))) (reduce lam)) := by
  have hpoly := SeededSourceInterfaceMenuResources.actual_source_compileC_polynomialFamily
    C d D Ag kg jg hC source reduce hkey hreduce hsource
  have hsecurity := hreceiver _ hpoly
  intro exponent
  obtain ⟨cutoff, hcutoff⟩ := hsecurity exponent
  refine ⟨cutoff, fun lam hlam hrole => ?_⟩
  have hgap := congrArg₂ (fun left right : ℝ => left - right)
    (SeededSourceInterfaceMenuResources.source_acceptance_eq_classical_kernel
      (actualSize C d D lam) (actualSize_ge_sixteen C d D lam hC) (reduce lam)
      (fun i => source _ (actualSize_ge_sixteen C d D lam hC i))
      (uniform (Bits (r lam))) (first lam) false)
    (SeededSourceInterfaceMenuResources.source_acceptance_eq_classical_kernel
      (actualSize C d D lam) (actualSize_ge_sixteen C d D lam hC) (reduce lam)
      (fun i => source _ (actualSize_ge_sixteen C d D lam hC i))
      (uniform (Bits (r lam))) (first lam) true)
  exact (congrArg (fun value : ℝ => |value|) hgap).le.trans (hcutoff lam hlam hrole)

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
    (reduce : ∀ lam i, NandArithmetic.Circuit (k lam+1) (actualInputWidth C d D lam i))
    (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i, ConstantSeededMenu.MapComplete (ot lam).firstCircuit (reduce lam i))
    (hsound : ∀ lam, cutoff ≤ lam → ∀ i, ConstantSeededMenu.MapSound (ot lam).firstCircuit (reduce lam i))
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
    (hreceiver : EncodedClassicalOriginalConditionalMenu.nativeReceiverSecurity kappa r k (fun lam => (ot lam).toOT.first)) :
    G.Finite := by
  obtain ⟨senderCutoff, hsmall⟩ := EncodedOriginalConditionalMenu.protectedRoles_eventually_lt_one kappa hrho
  apply SeededSourceInterfaceMenu.actualRole_sparse_source_exclusion C d D roleCutoff (max cutoff senderCutoff)
    hC hd hD kappa G hrole r k cap ST V ot allowed rho
    (fun lam hrole hlam => hsender lam hrole ((le_max_left _ _).trans hlam))
    (fun lam hrole hlam => hsmall lam hrole ((le_max_right _ _).trans hlam))
    hdecoder reduce
    (fun lam hlam => hcomplete lam ((le_max_left _ _).trans hlam))
    (fun lam hlam => hsound lam ((le_max_left _ _).trans hlam))
    (fun M hM => QuantumOracleBackend.fromClassical (source M hM)) hno hyes hdyadic
  exact actualMenu_gap_negligible_of_native_security C d D Ag kg jg hC kappa r k
    (fun lam => (ot lam).toOT.first) source reduce hkey hreduce hsource hreceiver

end NuSeal.Exploration.SeededSourceInterfaceClassicalMenu
