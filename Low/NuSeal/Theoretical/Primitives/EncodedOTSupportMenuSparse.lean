import Theoretical.Primitives.EncodedOTSupportMenuSource
import Theoretical.Primitives.EncodedOTSupportMenuResources

-- Lean 4.35 compatibility: retain the prior definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The actual protected-role sparse exclusion now uses the output probability
of a constructed finite quantum menu program. Every explicit dyadic menu entry
is included. The only external reduction content is a matrix-only Karp map
implemented by supplied NAND code and a polynomial bound on those gates.
This does not replace unrestricted-index §10.3 with actual-role §10.4. -/
noncomputable section
namespace NuSeal.EncodedOTSupportMenu
open EncodedOracleDAG FiniteRealLaw WrapperResources

abbrev actualInputWidth (C d D lam : Nat) (i : Fin (actualCount C d D lam)) :=
  matrixWidth (actualSize C d D lam i)

abbrev actualAnswerWidth (C d D lam : Nat) (hC : 16≤C)
    (i : Fin (actualCount C d D lam)) :=
  answerWidth (actualSize C d D lam i) (actualSize_ge_sixteen C d D lam hC i)

/-- Admission is derived for the entire actual menu. The source envelope can
be supplied directly by original_complete_polynomial_envelope, on the same
Complete.compile programs used in the output-law theorem. -/
theorem actual_source_compile_polynomialFamily (C d D Ag kg jg : Nat) (hC : 16≤C)
    {keyWidth : Nat → Nat}
    (source : ∀ M (hM : 16≤M),
      QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam) (actualInputWidth C d D lam i))
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag*(actualSize C d D lam i+1)^kg*(lam+1)^jg)
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16≤M),
      (source M hM).measuredResource ≤ bound.eval M) :
    QuantumOracleBackend.PolynomialFamily (fun lam =>
      compile (actualInputWidth C d D lam) (actualAnswerWidth C d D lam hC)
        (fun i => source _ (actualSize_ge_sixteen C d D lam hC i)) (reduce lam)) := by
  obtain ⟨bound, hbound⟩ := hsource
  apply actual_compile_polynomialFamily C d D Ag kg jg bound.coefficient bound.degree 0
    (actualInputWidth C d D) (fun lam => actualAnswerWidth C d D lam hC)
    (fun lam i => source _ (actualSize_ge_sixteen C d D lam hC i)) reduce hkey hreduce
  intro lam i
  simpa only [pow_zero, Nat.mul_one, Monomial.eval] using
    hbound _ (actualSize_ge_sixteen C d D lam hC i)

/-- §10.4 with the gap of the finite compiled receiver itself, whose law is
proved rather than postulated. Soundness of recovery is recovery_solverNo;
its YES bound is the original source-success theorem. -/
theorem actualRole_sparse_source_exclusion
    (C d D roleCutoff cutoff : Nat) (hC : 16≤C) (hd : 1≤d) (hD : 1≤D)
    (kappa : Nat → Nat) (G : Set Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff≤N → N≤kappa N ∧ kappa N≤N^D)
    (r k cap : Nat → Nat) (ST V : Nat → Type*)
    [∀ lam, Fintype (ST lam)] [∀ lam, Nonempty (ST lam)] [∀ lam, Fintype (V lam)]
    (ot : ∀ lam, CircuitOT (r lam) (k lam) (cap lam) (ST lam) (V lam))
    (allowed : ∀ lam, (V lam → Bool) → Prop) (rho : Nat → ℝ)
    (hsender : ∀ lam, lam ∈ actualRoleIndices kappa → cutoff≤lam →
      (ot lam).toOT.SenderBound (allowed lam) (rho lam))
    (hrho : ∀ lam, lam ∈ actualRoleIndices kappa → cutoff≤lam → rho lam<1)
    (hdecoder : ∀ lam choice receiver, allowed lam ((ot lam).decode choice receiver))
    (reduce : ∀ lam i, NandArithmetic.Circuit (k lam) (actualInputWidth C d D lam i))
    (hcomplete : ∀ lam, cutoff≤lam → ∀ i, MapComplete (ot lam).firstCircuit (reduce lam i))
    (hsound : ∀ lam, cutoff≤lam → ∀ i, MapSound (ot lam).firstCircuit (reduce lam i))
    (source : ∀ M (hM : 16≤M),
      QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1))
    (hno : ∀ M (hM : 16≤M), SolverNo hM (source M hM))
    (hyes : ∀ M (hM : 16≤M), M ∈ G → SolverYes hM (source M hM))
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2^e)
    (hreceiver : NegligibleOnProtectedRoles kappa (fun lam =>
      compiledGap (actualInputWidth C d D lam) (actualAnswerWidth C d D lam hC)
        (uniform (Bits (r lam))) (ot lam).toOT.first
        (fun i => source _ (actualSize_ge_sixteen C d D lam hC i)) (reduce lam))) :
    G.Finite := by
  apply actualRole_sparse_source_exclusion_from_receiver_security
    C d D roleCutoff cutoff kappa G _ hd hD hrole hdyadic hreceiver
  intro lam hprotected hlam hgood
  obtain ⟨M, hMG, hmenu⟩ := hgood
  obtain ⟨good, hgood⟩ := actualSize_surjective C d D lam M hmenu
  rw [compiledGap_eq_menu]
  apply source_menu_constant_gap (actualSize C d D lam)
    (actualSize_ge_sixteen C d D lam hC) (reduce lam)
    (fun i => source _ (actualSize_ge_sixteen C d D lam hC i))
    (ot lam) (allowed lam) (rho lam) (hsender lam hprotected hlam)
    (hrho lam hprotected hlam) (hdecoder lam) (uniform (Bits (r lam)))
    (hsound lam hlam) (fun i => hno _ _) good (hcomplete lam hlam good)
  exact hyes _ _ (hgood.symm ▸ hMG)

end NuSeal.EncodedOTSupportMenu

#print axioms NuSeal.EncodedOTSupportMenu.actual_source_compile_polynomialFamily
#print axioms NuSeal.EncodedOTSupportMenu.actualRole_sparse_source_exclusion
