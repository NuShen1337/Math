import Paper.Foundations.EffectiveCuts.UniversalCut
import Theoretical.Foundations.Oracle.PiLogic

/-! # Many-one reductions from the upper cut -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.low_graph (U : UnitGraph) :
    ∃ (Y : Threshold → Graph) (M : Threshold → ℕ), Run Zero Y ∧ Run Zero M ∧
      ∀ p, U.zone (Y p) ∧ (Y p).A = M p ∧ (Low p ↔ Equality (Y p)) := by
  obtain ⟨Y,M,s,hY,hM,_,he⟩ := U.cut (by norm_num : (0:ℚ) ≤ 0)
    (Run.fst : Run Zero (fun p : Threshold => p.1)) Run.snd (.const 0)
  refine ⟨Y,M,hY,hM,fun p => ?_⟩
  obtain ⟨hs,hz,_,_,ha,hv⟩ := he p
  refine ⟨hz,ha,?_⟩
  rw [Low,Equality,hv,Rat.cast_zero,zero_add]
  have hs' : (0:ℝ) < s p := by exact_mod_cast hs
  constructor
  · intro h
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs'.le (sub_nonpos.mpr h))
  · intro h
    by_contra! hn
    have hm := mul_pos hs' (sub_pos.mpr hn)
    exact (ne_of_gt (lt_max_of_lt_right hm)) h

/-- The two reverse implications in II 32.4 use the same graph and the same
integer target. Negative thresholds give a strictly positive gap. -/
theorem UnitGraph.upper_cut_tests (U : UnitGraph) :
    ∃ (Y : Threshold → Graph) (M : Threshold → ℕ), Run Zero Y ∧ Run Zero M ∧
      ∀ p, U.zone (Y p) ∧ (Y p).A = M p ∧
        (Low p ↔ Equality (Y p)) ∧ (Equality (Y p) ↔ Perfect (Y p,M p)) ∧
        (p.2 < 0 → 0 < (Y p).v) := by
  obtain ⟨Y,M,hy,hm,h⟩ := U.low_graph
  refine ⟨Y,M,hy,hm,fun p => ?_⟩
  obtain ⟨hz,he,hl⟩ := h p
  refine ⟨hz,he,hl,?_,?_⟩
  · change (Y p).v = 0 ↔ (Y p).a = ((M p:ℚ):ℝ)
    rw [Graph.gap,he,sub_eq_zero,Rat.cast_natCast]
  · intro hn
    have ht : (p.2:ℝ) < 0 := by exact_mod_cast hn
    have hf : ¬ Low p := not_le.mpr (ht.trans_le p.1.nonneg)
    exact lt_of_le_of_ne (Y p).gap_nonneg (Ne.symm (mt hl.mpr hf))

theorem low_equality : ManyOne Low Equality := by
  obtain ⟨U⟩ := unit_graph_exists
  obtain ⟨Y,_,hy,_,h⟩ := U.upper_cut_tests
  exact ⟨Y,hy,fun p => (h p).2.2.1⟩

theorem low_perfect : ManyOne Low Perfect := by
  obtain ⟨U⟩ := unit_graph_exists
  obtain ⟨Y,M,hy,hm,h⟩ := U.upper_cut_tests
  exact ⟨_,hy.pair hm.toRat,fun p => (h p).2.2.1.trans (h p).2.2.2.1⟩

end BoundaryDomains.Effective
