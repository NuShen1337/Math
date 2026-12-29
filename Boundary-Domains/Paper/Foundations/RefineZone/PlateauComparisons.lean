import Paper.Foundations.RefineZone.PlateauIndex

/-! # The three reverse comparisons from an integer plateau -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

theorem UnitGraph.upper_class (U : UnitGraph) (δ : ℚ) :
    ManyOne (U.atMost δ) Low := by
  apply U.class_reduction (p:=fun T => T.v ≤ (δ:ℝ)) δ (Graph.empty 0,-1)
  · change ¬ (Graph.empty 0).a ≤ ((-1:ℚ):ℝ)
    rw [Graph.empty_soft]
    norm_num
  · intro T M he
    change T.v ≤ (δ:ℝ) ↔ T.a ≤ (((M:ℚ)+δ:ℚ):ℝ)
    rw [Graph.gap,Rat.cast_add,Rat.cast_natCast,he]
    constructor <;> intro h <;> linarith

theorem UnitGraph.lower_class (U : UnitGraph) (δ : ℚ) :
    ManyOne (U.atLeast δ) High := by
  apply U.class_reduction (p:=fun T => (δ:ℝ) ≤ T.v) δ (Graph.empty 0,1)
  · change ¬ ((1:ℚ):ℝ) ≤ (Graph.empty 0).a
    rw [Graph.empty_soft]
    norm_num
  · intro T M he
    change (δ:ℝ) ≤ T.v ↔ (((M:ℚ)+δ:ℚ):ℝ) ≤ T.a
    rw [Graph.gap,Rat.cast_add,Rat.cast_natCast,he]
    constructor <;> intro h <;> linarith

theorem UnitGraph.equal_class (U : UnitGraph) (δ : ℚ) :
    ManyOne (U.atValue δ) Perfect := by
  apply U.class_reduction (p:=fun T => T.v = (δ:ℝ)) δ (Graph.empty 0,-1)
  · change ¬ (Graph.empty 0).a = ((-1:ℚ):ℝ)
    rw [Graph.empty_soft]
    norm_num
  · intro T M he
    change T.v = (δ:ℝ) ↔ T.a = (((M:ℚ)+δ:ℚ):ℝ)
    rw [Graph.gap,Rat.cast_add,Rat.cast_natCast,he]
    constructor <;> intro h <;> linarith

end BoundaryDomains.Effective
