import Theoretical.Transfer.MaskedSource
import Theoretical.Transfer.OriginalReduction

/-!
§9.4's finite original-source composition with the actual affine isolation
law and independently averaged mask, replacing the abstract isolation-mass
premise. Primitive security, public-view regeneration, source encoding, and
every-answer compiler reconstruction remain explicit interfaces.
-/
namespace NuSeal
open FiniteRealLaw RingEncoding

/-- Positive mass of a joint sample implies positive conditional output mass.
No lower bound or full-support condition on the first law is required. -/
theorem joint_positive_conditional_weight {A B : Type*} [Fintype A] [Fintype B]
    (mu : FiniteRealLaw A) (K : A → FiniteRealLaw B) (a : A) (b : B)
    (h : 0 < (mu.joint K).weight (a, b)) : 0 < (K a).weight b := by
  by_contra hb
  have hb' : (K a).weight b ≤ 0 := le_of_not_gt hb
  have hn := mul_nonpos_of_nonneg_of_nonpos (mu.nonneg a) hb'
  exact (not_lt_of_ge hn) h

/-- The executable inverse-mask path feeds the original same-radius check.
Only source-verifier soundness is needed; XOR is never used as a norm isometry,
and this check remains sound even for a bad isolation slice. -/
theorem maskedSource_finalSourceCheck {ell d r t z : ℕ}
    (p : SourceParameters) (S : Fin t → Fin r → Int)
    (verify : BinaryWord ell → Bool) (decode : BinaryWord ell → Fin r → Fin d → Int)
    (hdecode : ∀ u, verify u = true →
      CoefficientCoreRelation p.radius p.scale S (decode u))
    (h : IsolationOutcome ell) (eta u : BinaryWord ell)
    (haccept : maskedSourceVerifier verify h eta u = true) :
    finalSourceCheck (z := z) p S (decode (u + eta)) = true :=
  finalSourceCheck_complete p S (decode (u + eta))
    (hdecode (u + eta) (maskedSourceVerifier_sound verify h eta u haccept))

/-- Original-radius source recovery with concrete P10/P11, exact all-input
source/point functionality, and mask averaging. The real experiment is lifted
with a dummy bookkeeping word; its public test ignores that word. Source
outputs retain their sampled mask only for inverse-XOR reconstruction.

No isolated witness, count, or success certificate is supplied to `source`.
`hio` must concern the entire regenerated public view and its actual test.
There is no axiom asserting iO/OT security or the final hardness conclusion. -/
theorem finite_affine_original_source_recovery
    {Pub Desc Out : Type*} [Fintype Pub] [Fintype Desc] [Fintype Out]
    {ell : ℕ} (N : Nat) (hN : 16 ≤ N)
    (S : Fin (N ^ 2) → Fin (N ^ 2) → Int)
    (sourceVerifier : BinaryWord ell → Bool)
    (hyes : ∃ w, sourceVerifier w = true)
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (run : Pub × Desc → FiniteRealLaw Out)
    (good : Pub × Desc → Prop) (test : Out → Bool)
    (point : BinaryWord ell → FiniteRealLaw Out)
    (source : IsolationOutcome ell → BinaryWord ell → FiniteRealLaw Out)
    (decode : IsolationOutcome ell → BinaryWord ell → Out →
      Fin (N ^ 2) → Fin 256 → Int)
    (nuE deltaSim deltaSource epsilon0 : ℝ) (R : Nat)
    (hgood : ∀ context, good context →
      1 - nuE ≤ (run context).prob (fun out => test out = true))
    (hsim : |((freshContext keyLaw H).joint run).prob
      (fun contextOut => test contextOut.2 = true) -
        ((uniform (BinaryWord ell)).joint point).prob (fun out => test out.2 = true)|
      ≤ deltaSim)
    (hio : ∀ h eta p,
      maskedSourceVerifier sourceVerifier h eta = pointVerifier p →
      |(source h eta).prob (fun out => test out = true) -
        (point p).prob (fun out => test out = true)| ≤ deltaSource)
    (hreconstruct : ∀ h, isolationCount (verifierSolutions sourceVerifier) h = 1 →
      ∀ eta out, 0 < (source h eta).weight out → test out = true →
        CoefficientCoreRelation
          (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale
          S (decode h eta out))
    (heps : 0 < epsilon0) (hmass : epsilon0 ≤ (freshContext keyLaw H).prob good)
    (hnu : nuE ≤ 1 / 4) (hloss : deltaSim + deltaSource ≤ epsilon0 / 4)
    (hR : 16 * (isolationMenuLength ell : ℝ) / epsilon0 ≤ (R : ℝ)) :
    2 / 3 < (((isolationLaw ell).joint
      (fun h => (uniform (BinaryWord ell)).joint (source h))).iid R).prob
        (fun trials => ∃ i,
          finalSourceCheck (z := (generatedSourceParameters N hN).width - 2 * N ^ 2)
            (generatedSourceParameters N hN) S
            (decode (trials i).1 (trials i).2.1 (trials i).2.2) = true) := by
  let liftedRun : Pub × Desc → FiniteRealLaw (BinaryWord ell × Out) :=
    fun context => (run context).map (fun out => (0, out))
  have hgood' : ∀ context, good context →
      1 - nuE ≤ (liftedRun context).prob (fun out => test out.2 = true) := by
    intro context hc
    simpa only [liftedRun, prob_map] using hgood context hc
  have hreal : ((freshContext keyLaw H).joint liftedRun).prob
      (fun out => test out.2.2 = true) =
      ((freshContext keyLaw H).joint run).prob (fun out => test out.2 = true) := by
    rw [prob_joint, prob_joint]
    apply expect_congr
    intro context
    simp only [liftedRun, prob_map]
  have hsim' : |((freshContext keyLaw H).joint liftedRun).prob
      (fun out => test out.2.2 = true) -
        ((uniform (BinaryWord ell)).joint point).prob (fun out => test out.2 = true)|
      ≤ deltaSim := by rw [hreal]; exact hsim
  have hsource : ∀ h, isolationCount (verifierSolutions sourceVerifier) h = 1 →
      |((uniform (BinaryWord ell)).joint point).prob (fun out => test out.2 = true) -
        ((uniform (BinaryWord ell)).joint (source h)).prob (fun out => test out.2 = true)|
      ≤ deltaSource := by
    intro h hi
    rw [abs_sub_comm]
    exact isolated_source_point_comparison sourceVerifier h hi (source h) point test
      deltaSource (hio h)
  have hW : (verifierSolutions sourceVerifier).Nonempty := by
    obtain ⟨w, hw⟩ := hyes
    exact ⟨w, (mem_verifierSolutions sourceVerifier w).mpr hw⟩
  apply finite_original_source_recovery N hN S keyLaw H liftedRun good
    (fun out => test out.2) ((uniform (BinaryWord ell)).joint point)
    (isolationLaw ell) (fun h => isolationCount (verifierSolutions sourceVerifier) h = 1)
    (fun h => (uniform (BinaryWord ell)).joint (source h))
    (fun h out => decode h out.1 out.2)
    nuE deltaSim deltaSource epsilon0 (isolationMenuLength ell : ℝ) R
    hgood' hsim' hsource
  · intro h hi out hs ht
    exact hreconstruct h hi out.1 out.2
      (joint_positive_conditional_weight (uniform (BinaryWord ell)) (source h) out.1 out.2 hs) ht
  · exact heps
  · exact hmass
  · exact hnu
  · exact hloss
  · exact_mod_cast isolationMenuLength_pos ell
  · exact affine_isolation_probability (verifierSolutions sourceVerifier) hW
  · exact hR

end NuSeal
