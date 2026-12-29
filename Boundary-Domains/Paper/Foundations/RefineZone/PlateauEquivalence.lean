import Paper.Foundations.RefineZone.PlateauComparisons
import Paper.Foundations.SafeZone.PositiveShift
import Paper.Foundations.Safe.LowReduction

/-! # Many-one equivalences by finite graph searches alone -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

theorem positive_equivalences_direct (U : UnitGraph) {δ : ℚ} (hd : 0 < δ) :
    (ManyOne Low (U.atMost δ) ∧ ManyOne (U.atMost δ) Low) ∧
    (ManyOne High (U.atLeast δ) ∧ ManyOne (U.atLeast δ) High) ∧
    (ManyOne Perfect (U.atValue δ) ∧ ManyOne (U.atValue δ) Perfect) := by
  obtain ⟨hl,hh,hp⟩ := U.shifted_tests hd
  exact ⟨⟨hl,U.upper_class δ⟩,⟨hh,U.lower_class δ⟩,⟨hp,U.equal_class δ⟩⟩

theorem zero_equivalences_direct (U : UnitGraph) :
    U.atValue 0 = U.atMost 0 ∧ ManyOne Low (U.atValue 0) ∧ ManyOne (U.atValue 0) Low := by
  have he : U.atValue 0 = U.atMost 0 := by
    funext T
    apply propext
    rw [UnitGraph.atMost,UnitGraph.atValue,Rat.cast_zero,
      le_antisymm_iff,and_iff_left T.gap_nonneg]
  obtain ⟨Y,_,hy,_,hf⟩ := U.low_graph
  refine ⟨he,⟨Y,hy,fun p => ?_⟩,he.symm ▸ U.upper_class 0⟩
  rw [UnitGraph.atValue,and_iff_right (hf p).1,Rat.cast_zero]
  exact (hf p).2.2

end BoundaryDomains.Effective
