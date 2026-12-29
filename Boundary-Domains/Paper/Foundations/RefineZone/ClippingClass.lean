import Paper.Foundations.RefineZone.PlateauEquivalence
import Paper.Foundations.RefineOffset.PrescribedClipping

/-! # A single decidable clipping class for all input parameters -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

theorem clipping_class :
    ∃ U : UnitGraph, Computes Zero U.zone ∧
      (∃ m : Graph → ℕ, Run Zero m ∧ ∀ T, U.zone T → T.A = m T) ∧
      (∃ (Y : Graph × ℚ × ℕ × ℚ → Graph) (M : Graph × ℚ × ℕ × ℚ → ℕ),
        Run Zero Y ∧ Run Zero M ∧
        ∀ (T : Graph) (q : ℚ) (s : ℕ) (η : ℚ), 1 ≤ s → 0 ≤ η →
          ∀ i : ℤ, (s:ℚ)*q = i →
          let G := Y (T,q,s,η)
          let m := M (T,q,s,η)
          U.zone G ∧ G.G.Connected ∧ Clip.plateau G.G m ∧ G.A = (m:ℝ) ∧
            G.v = max 0 ((η:ℝ)+(s:ℝ)*(T.a-(q:ℝ)))) ∧
      (U.atValue 0 = U.atMost 0 ∧ ManyOne Low (U.atValue 0) ∧ ManyOne (U.atValue 0) Low) ∧
      ∀ η : ℚ, 0 < η →
        (ManyOne Low (U.atMost η) ∧ ManyOne (U.atMost η) Low) ∧
        (ManyOne High (U.atLeast η) ∧ ManyOne (U.atLeast η) High) ∧
        (ManyOne Perfect (U.atValue η) ∧ ManyOne (U.atValue η) Perfect) := by
  obtain ⟨U⟩ := unit_graph_exists
  exact ⟨U,U.zone_decision,U.index_run,U.prescribed_clip,zero_equivalences_direct U,
    fun _ hp => positive_equivalences_direct U hp⟩

end BoundaryDomains.Effective
