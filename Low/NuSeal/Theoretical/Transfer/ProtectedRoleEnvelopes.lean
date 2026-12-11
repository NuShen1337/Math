import Theoretical.Transfer.Encoded.EncodedOriginalSecurityEnvelopes
import Theoretical.Transfer.SparseRoleCoverage
import Theoretical.Transfer.AsymptoticBudgets

/-! Resource and loss transfer from genuine primitive indices to legal original
indices. No coverage outside the actual protected role collection is assumed.
The zero extension is proof data, never a branch executed by a reduction. -/
noncomputable section
namespace NuSeal.ProtectedRoleEnvelopes
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalSecurityEnvelopes

/-- A loss on legal original indices, extended by zero solely for asymptotic
arithmetic. The actual algorithms do not decide this predicate. -/
def originalRoleGap (role : Nat → Nat) (gap : Nat → ℝ) (N : Nat) : ℝ := by
  classical
  exact if ActualRoleLegalIndex N then gap (role N) else 0

theorem originalRoleGap_eq (role : Nat → Nat) (gap : Nat → ℝ)
    {N : Nat} (hN : ActualRoleLegalIndex N) : originalRoleGap role gap N = gap (role N) := by
  simp [originalRoleGap, hN]

/-- Restricted primitive security suffices for negligible loss at every legal
original index. No injectivity, monotonicity or computability of role is used. -/
theorem negligible_originalRoleGap (role : Nat → Nat) (gap : Nat → ℝ)
    (hsecurity : NegligibleOnProtectedRoles role gap) (cutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N → N ≤ role N) :
    Negligible (originalRoleGap role gap) := by
  intro k
  obtain ⟨L,hL⟩ := hsecurity k
  refine ⟨max L cutoff, ?_⟩
  intro N hN
  by_cases hlegal : ActualRoleLegalIndex N
  · rw [originalRoleGap_eq role gap hlegal]
    have hr := hrole N hlegal ((le_max_right _ _).trans hN)
    have hp : role N ∈ actualRoleIndices role := ⟨N,hlegal,rfl⟩
    have hbound := hL (role N) (((le_max_left _ _).trans hN).trans hr) hp
    apply hbound.trans
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right hr 1
  · simp only [originalRoleGap, ite_eq_right hlegal, abs_zero]
    positivity

/-- Every admitted original wrapper is also a genuine program within the same
monomial at the larger primitive parameter. -/
theorem kernelComparison_role {width : Nat → Nat} (bound : Monomial)
    (role : Nat → Nat) (left right : ∀ lam, FiniteRealLaw (Bits (width lam)))
    (rho : Nat → ℝ) {N : Nat} (hN : ActualRoleLegalIndex N) (hlower : N ≤ role N)
    (hcomparison : KernelComparison (AllowedTest bound (role N) (width (role N)))
      (rho (role N)) (left (role N)) (right (role N))) :
    KernelComparison (AllowedTest bound N (width (role N)))
      (originalRoleGap role rho N) (left (role N)) (right (role N)) := by
  rw [originalRoleGap_eq role rho hN]
  intro test htest
  exact hcomparison test (allowedTest_role bound hlower htest)

/-- The same selected sender slot remains outside all payload/test quantifiers
when reducing the admitted class from primitive lambda to original N. -/
theorem senderKernelBound_role
    {width keyWidth : Nat → Nat} {RT ST : Nat → Type*}
    [∀ lam, Fintype (ST lam)] [∀ lam, Nonempty (ST lam)]
    (bound : Monomial) (role : Nat → Nat)
    (ot : ∀ lam, TwoMessageOT (RT lam) (ST lam) (Bits (keyWidth lam)) (Bits (width lam)))
    (rho : Nat → ℝ) {N : Nat} (hN : ActualRoleLegalIndex N) (hlower : N ≤ role N)
    (hsecurity : (ot (role N)).SenderKernelBound
      (AllowedTest bound (role N) (width (role N))) (rho (role N))) :
    (ot (role N)).SenderKernelBound (AllowedTest bound N (width (role N)))
      (originalRoleGap role rho N) := by
  rw [originalRoleGap_eq role rho hN]
  intro key
  obtain ⟨slot,hslot⟩ := hsecurity key
  exact ⟨slot, fun payload payload' heq test htest =>
    hslot payload payload' heq test (allowedTest_role bound hlower htest)⟩

/-- Pointwise receiver comparisons and their negligible loss are transported
together, retaining security restricted to the actually used role indices. -/
theorem receiver_family_at_original_indices
    {width : Nat → Nat} (bound : Monomial) (role : Nat → Nat)
    (left right : ∀ lam, FiniteRealLaw (Bits (width lam)))
    (rho : Nat → ℝ) (hdecay : NegligibleOnProtectedRoles role rho)
    (roleCutoff securityCutoff : Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ role N)
    (hcomparison : ∀ lam, lam ∈ actualRoleIndices role → securityCutoff ≤ lam →
      KernelComparison (AllowedTest bound lam (width lam)) (rho lam) (left lam) (right lam)) :
    Negligible (originalRoleGap role rho) ∧
      ∀ N, ActualRoleLegalIndex N → max roleCutoff securityCutoff ≤ N →
        KernelComparison (AllowedTest bound N (width (role N)))
          (originalRoleGap role rho N) (left (role N)) (right (role N)) := by
  refine ⟨negligible_originalRoleGap role rho hdecay roleCutoff hrole, ?_⟩
  intro N hlegal hlarge
  have hlower := hrole N hlegal ((le_max_left _ _).trans hlarge)
  exact kernelComparison_role bound role left right rho hlegal hlower
    (hcomparison (role N) ⟨N,hlegal,rfl⟩ (((le_max_right _ _).trans hlarge).trans hlower))

/-- The original three numerical budgets follow from security only at each
actually used role. Outer and image OT remain distinct, and the image sender
support-separation threshold is not folded into the extraction error. -/
theorem eventual_original_budgets_from_protected_roles
    (outerRole imageRole gcRole sourceRole : Nat → Nat)
    (roleCutoff : Nat)
    (houter : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ outerRole N)
    (himage : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ imageRole N)
    (hgc : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ gcRole N)
    (hsource : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ sourceRole N)
    (lw known imageTape payload : Nat → Nat)
    (hlw : PolynomiallyBounded lw) (hknown : PolynomiallyBounded known)
    (htape : PolynomiallyBounded imageTape) (hpayload : PolynomiallyBounded payload)
    (outerSender outerReceiver imageSender imageReceiver gcIO sourceIO : Nat → ℝ)
    (hOS : NegligibleOnProtectedRoles outerRole outerSender)
    (hOR : NegligibleOnProtectedRoles outerRole outerReceiver)
    (hIS : NegligibleOnProtectedRoles imageRole imageSender)
    (hIR : NegligibleOnProtectedRoles imageRole imageReceiver)
    (hGC : NegligibleOnProtectedRoles gcRole gcIO)
    (hSrc : NegligibleOnProtectedRoles sourceRole sourceIO)
    (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce) :
    ∃ cutoff, ∀ N, ActualRoleLegalIndex N → cutoff ≤ N →
      imageSender (imageRole N) < 1 ∧
      KE.endpointLoss (lw N) (known N) (imageTape N)
        (outerSender (outerRole N)) (imageReceiver (imageRole N)) (gcIO (gcRole N)) ≤
          (orientedThreshold (inverseThreshold Ca da N) (payload N) : ℝ)/16 ∧
      (lw N : ℝ)*outerReceiver (outerRole N) + sourceIO (sourceRole N) ≤
        (inverseThreshold Ce de N : ℝ)/4 := by
  obtain ⟨cutoff,hbound⟩ := AsymptoticBudgets.eventual_original_budgets
    lw known imageTape payload hlw hknown htape hpayload
    (originalRoleGap outerRole outerSender) (originalRoleGap outerRole outerReceiver)
    (originalRoleGap imageRole imageSender) (originalRoleGap imageRole imageReceiver)
    (originalRoleGap gcRole gcIO) (originalRoleGap sourceRole sourceIO)
    (negligible_originalRoleGap outerRole outerSender hOS roleCutoff houter)
    (negligible_originalRoleGap outerRole outerReceiver hOR roleCutoff houter)
    (negligible_originalRoleGap imageRole imageSender hIS roleCutoff himage)
    (negligible_originalRoleGap imageRole imageReceiver hIR roleCutoff himage)
    (negligible_originalRoleGap gcRole gcIO hGC roleCutoff hgc)
    (negligible_originalRoleGap sourceRole sourceIO hSrc roleCutoff hsource)
    Ca da Ce de hCa hCe
  refine ⟨cutoff, fun N hlegal hlarge => ?_⟩
  simpa only [originalRoleGap_eq _ _ hlegal] using hbound N hlarge

end NuSeal.ProtectedRoleEnvelopes

#print axioms NuSeal.ProtectedRoleEnvelopes.originalRoleGap
#print axioms NuSeal.ProtectedRoleEnvelopes.originalRoleGap_eq
#print axioms NuSeal.ProtectedRoleEnvelopes.negligible_originalRoleGap
#print axioms NuSeal.ProtectedRoleEnvelopes.kernelComparison_role
#print axioms NuSeal.ProtectedRoleEnvelopes.senderKernelBound_role
#print axioms NuSeal.ProtectedRoleEnvelopes.receiver_family_at_original_indices
#print axioms NuSeal.ProtectedRoleEnvelopes.eventual_original_budgets_from_protected_roles
