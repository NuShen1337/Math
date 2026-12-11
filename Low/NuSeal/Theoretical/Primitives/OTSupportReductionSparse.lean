import Theoretical.Primitives.OTSupportReductionMenu

/-!
# Sparse source exclusion for the constructed receiver tests

The scalar `hreduction` premise of the coverage-only theorems is discharged
here from circuit support separation, witness-preserving YES maps, integer
NO-map bounds, and actual solver/check output laws. NP/PCP map construction
and resource-class membership remain explicit obligations; no cryptographic
security statement is inferred from worst-case NP-hardness.
-/
namespace NuSeal.OTSupportReduction
open FiniteRealLaw

/-- Enlarging a fixed polynomial envelope to C ≥ 16 avoids illegal source
parameters even in the finite prefix. This does not assume anything about G. -/
theorem reductionIndexBound_ge_sixteen (C d lam : Nat) (hC : 16 ≤ C) :
    16 ≤ reductionIndexBound C d lam := by
  have hp : 1 ≤ (lam + 1) ^ d := Nat.one_le_pow d _ (by omega)
  have hm := Nat.mul_le_mul_left C hp
  unfold reductionIndexBound
  omega

theorem paddedSourceIndex_ge_sixteen (C d lam : Nat) (hC : 16 ≤ C) :
    16 ≤ paddedSourceIndex C d lam :=
  le_trans (reductionIndexBound_ge_sixteen C d lam hC)
    (le_nextPowerOfTwo (reductionIndexBound C d lam))

/-- §10.3 exclusion with the actual original-check receiver gap in the primitive
security premise. There is no unproved constant-gap premise in this theorem. -/
theorem sparse_source_exclusion
    (C d cutoff : Nat) (hC : 16 ≤ C) (hd : 1 ≤ d) (G : Set Nat)
    (r k cap : Nat → Nat) (ST V : Nat → Type*)
    [∀ lam, Fintype (ST lam)] [∀ lam, Nonempty (ST lam)] [∀ lam, Fintype (V lam)]
    (ot : ∀ lam, CircuitOT (r lam) (k lam) (cap lam) (ST lam) (V lam))
    (allowed : ∀ lam, (V lam → Bool) → Prop) (rho : Nat → ℝ)
    (hsender : ∀ lam, cutoff ≤ lam → (ot lam).toOT.SenderBound (allowed lam) (rho lam))
    (hrho : ∀ lam, cutoff ≤ lam → rho lam < 1)
    (hdecoder : ∀ lam choice receiver, allowed lam ((ot lam).decode choice receiver))
    (maps : ∀ lam, SourceMapData (r lam) (k lam) (cap lam) (paddedSourceIndex C d lam))
    (hcomplete : ∀ lam, cutoff ≤ lam → (maps lam).Complete)
    (hsound : ∀ lam, cutoff ≤ lam → (maps lam).Sound)
    (hbinary : ∀ lam, cutoff ≤ lam → (maps lam).Binary)
    (solve : ∀ lam, SourceMatrix (paddedSourceIndex C d lam) →
      FiniteRealLaw (SourceOutput (paddedSourceIndex C d lam) (paddedSourceIndex_ge_sixteen C d lam hC)))
    (hsolver : ∀ lam, paddedSourceIndex C d lam ∈ G →
      SolverYes _ (paddedSourceIndex_ge_sixteen C d lam hC) (solve lam))
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e)
    (hreceiver : Negligible (fun lam => receiverGap (uniform (Bits (r lam)))
      (ot lam).toOT.first ((maps lam).reduce (ot lam).firstCircuit) (solve lam)
      (originalCheck _ (paddedSourceIndex_ge_sixteen C d lam hC)))) : G.Finite := by
  apply sparse_source_exclusion_from_receiver_security C d cutoff G _ (by omega) hd hdyadic hreceiver
  intro lam hlam hgood
  exact source_receiver_constant_gap _ (ot lam) (allowed lam) (rho lam)
    (hsender lam hlam) (hrho lam hlam) (hdecoder lam) (uniform (Bits (r lam))) (maps lam)
    (hcomplete lam hlam) (hsound lam hlam) (hbinary lam hlam) (solve lam) (hsolver lam hgood)

/-- The index type is the entire explicit menu, not its unknown good subset. -/
abbrev ActualMenu (C d D lam : Nat) := {M : Nat // M ∈ actualRoleSourceMenu C d D lam}

theorem actualMenu_ge_sixteen (C d D lam : Nat) (hC : 16 ≤ C) (i : ActualMenu C d D lam) :
    16 ≤ i.val :=
  le_trans (reductionIndexBound_ge_sixteen C d lam hC)
    ((mem_actualRoleSourceMenu_iff C d D lam i.val).mp i.property).2.1

/-- §10.4 exclusion using only protected-role receiver security. The actual menu
OR is proved to have its gap from any good coordinate, even if all coordinate
outputs are correlated. `hrefines` is a check-marginal equality, discharged by
`freshMenuRun_refines` for explicit independent fresh solver calls. -/
theorem actualRole_sparse_source_exclusion
    (C d D roleCutoff cutoff : Nat) (hC : 16 ≤ C) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (kappa : Nat → Nat) (G : Set Nat)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → N ≤ kappa N ∧ kappa N ≤ N ^ D)
    (r k cap : Nat → Nat) (ST V : Nat → Type*)
    [∀ lam, Fintype (ST lam)] [∀ lam, Nonempty (ST lam)] [∀ lam, Fintype (V lam)]
    (ot : ∀ lam, CircuitOT (r lam) (k lam) (cap lam) (ST lam) (V lam))
    (allowed : ∀ lam, (V lam → Bool) → Prop) (rho : Nat → ℝ)
    (hsender : ∀ lam, lam ∈ actualRoleIndices kappa → cutoff ≤ lam →
      (ot lam).toOT.SenderBound (allowed lam) (rho lam))
    (hrho : ∀ lam, lam ∈ actualRoleIndices kappa → cutoff ≤ lam → rho lam < 1)
    (hdecoder : ∀ lam choice receiver, allowed lam ((ot lam).decode choice receiver))
    (maps : ∀ lam (i : ActualMenu C d D lam), SourceMapData (r lam) (k lam) (cap lam) i.val)
    (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i, (maps lam i).Complete)
    (hsound : ∀ lam, cutoff ≤ lam → ∀ i, (maps lam i).Sound)
    (hbinary : ∀ lam, cutoff ≤ lam → ∀ i, (maps lam i).Binary)
    (solve : ∀ lam (i : ActualMenu C d D lam), SourceMatrix i.val →
      FiniteRealLaw (SourceOutput i.val (actualMenu_ge_sixteen C d D lam hC i)))
    (hsolver : ∀ lam (i : ActualMenu C d D lam), i.val ∈ G →
      SolverYes i.val (actualMenu_ge_sixteen C d D lam hC i) (solve lam i))
    (run : ∀ lam, Bits (k lam) → FiniteRealLaw (ActualMenu C d D lam → Bool))
    (hrefines : ∀ lam, MenuRefines (fun i => (maps lam i).reduce (ot lam).firstCircuit)
      (solve lam) (fun i => originalCheck i.val (actualMenu_ge_sixteen C d D lam hC i)) (run lam))
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e)
    (hreceiver : NegligibleOnProtectedRoles kappa (fun lam =>
      menuGap (uniform (Bits (r lam))) (ot lam).toOT.first (run lam))) : G.Finite := by
  apply actualRole_sparse_source_exclusion_from_receiver_security
    C d D roleCutoff cutoff kappa G _ hd hD hrole hdyadic hreceiver
  intro lam hprotected hlam hgood
  obtain ⟨M, hMG, hmenu⟩ := hgood
  let good : ActualMenu C d D lam := ⟨M, hmenu⟩
  exact source_menu_constant_gap (ot lam) (allowed lam) (rho lam)
    (hsender lam hprotected hlam) (hrho lam hprotected hlam) (hdecoder lam)
    (uniform (Bits (r lam))) (fun i : ActualMenu C d D lam => i.val)
    (actualMenu_ge_sixteen C d D lam hC) (maps lam) (hsound lam hlam) (hbinary lam hlam)
    (solve lam) (run lam) (hrefines lam) good (hcomplete lam hlam good) (hsolver lam good hMG)

end NuSeal.OTSupportReduction
