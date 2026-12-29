import Paper.Foundations.SafeZone.ZoneReadout

/-! # Computing the plateau from a finite branch decomposition -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

theorem UnitGraph.index_run (U : UnitGraph) :
    ∃ M : Graph → ℕ, Run Zero M ∧ ∀ T, U.zone T → T.A = M T := by
  have ht : Run Zero (fun p : Graph × ℕ × ℕ × ℕ × ℕ => p.1) := Run.fst
  have hc := U.branch_check ht Run.snd.left Run.snd.right.left
    Run.snd.right.right.left Run.snd.right.right.right
  have hs := (U.zone_decision.not.comp ht).or hc
  have hh (T : Graph) := (U.zone_bounded T).mp
  obtain ⟨f,hf,he⟩ := hs.lists.select (by
    intro T
    by_cases hz : U.zone T
    · obtain ⟨h,_,b,_,k,_,M,_,hM⟩ := hh T hz
      exact ⟨(h,b,k,M),Or.inr hM⟩
    · exact ⟨(0,0,0,0),Or.inl hz⟩)
  refine ⟨_,hf.right.right.right,fun T hz => ?_⟩
  obtain ⟨hk,hM,hs,⟨i⟩⟩ := (he T).resolve_left (not_not.mpr hz)
  exact (same_strict i).trans
    (U.branch_formula (fromBits (f T).1 (f T).2.1) hk hM hs).2.2.1

/-- On the recognized class the value at order one is a computable integer.
Invalid graphs go to the specified negative instance. -/
theorem UnitGraph.valid_input (U : UnitGraph) {p : Graph → Prop}
    {u : Threshold → Prop} (δ : ℚ) (N : Threshold) (hn : ¬ u N)
    (h : ∀ T, U.zone T → (p T ↔ u (T,FiniteTest.value (T,1,0)+δ))) :
    ManyOne (fun T => U.zone T ∧ p T) u := by
  obtain ⟨M,hM,he⟩ := U.index_run
  have hv := hM.toRat.qadd (.const δ)
  refine ⟨_,U.zone_decision.ite (Run.id.pair hv) (.const N),fun T => ?_⟩
  by_cases hz : U.zone T
  · have eq : FiniteTest.value (T,1,0) = (M T : ℚ) := by
      exact_mod_cast (UnitGraph.zone_order_one hz).trans (he T hz)
    simpa only [hz, ite_true, true_and, id_eq, eq] using h T hz
  · simp [hz,hn]

theorem UnitGraph.class_reduction (U : UnitGraph) {p : Graph → Prop}
    {u : Threshold → Prop} (δ : ℚ) (N : Threshold) (hn : ¬ u N)
    (h : ∀ T : Graph, ∀ M : ℕ, T.A = M → (p T ↔ u (T,(M:ℚ)+δ))) :
    ManyOne (fun T => U.zone T ∧ p T) u := by
  apply U.valid_input δ N hn
  intro T hz
  obtain ⟨_,M,_,_,he⟩ := UnitGraph.zone_structure hz
  have eq : FiniteTest.value (T,1,0) = (M:ℚ) := by
    exact_mod_cast (UnitGraph.zone_order_one hz).trans he
  rw [eq]
  exact h T M he

end BoundaryDomains.Effective
