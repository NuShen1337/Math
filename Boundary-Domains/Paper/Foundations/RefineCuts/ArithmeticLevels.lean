import Paper.Foundations.RealInput.RealOrder
import Statement.Foundations.RefineCuts.RationalAxis
import Theoretical.Foundations.RefineCuts.RationalAxisRead
import Paper.Foundations.FiniteTestSteps.IntegerEnumeration
import Paper.Foundations.Safe.DecisionQueries
import Theoretical.Foundations.Oracle.PiLogic
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # The two weak arithmetic cuts and their intersection -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open FiniteTest

theorem rational_lower :
    Lists Zero (fun p : Threshold => (p.2:ℝ) < strict .rational p.1.G.Adj) := by
  have h : Lists Zero (fun y : Threshold × (ℕ × ℚ) =>
      y.1.2 < y.2.2 ∧ 0 < y.2.1 ∧ 0 ≤ (0:ℚ) ∧
      (y.2.2:ℝ) ≤ optimum .rational y.1.1.G.Adj y.2.1 ((0:ℚ):ℝ)) :=
    (Run.fst.right.qlt Run.snd.right).lists.and
      ((enumerates_optimum true).comp
        (Run.fst.left.pair (Run.snd.left.pair ((Run.const 0).pair Run.snd.right))))
  refine h.exists_code.ext ?_
  intro p
  simp only [Rat.cast_zero]
  constructor
  · rintro ⟨⟨d,r⟩,hr,hd,_,hs⟩
    exact lt_of_lt_of_le (show (p.2:ℝ) < (r:ℝ) by exact_mod_cast hr)
      (hs.trans (optimum_le_envelope _ _ hd le_rfl))
  · intro hp
    obtain ⟨d,hd,hs⟩ := (envelope_gt_iff le_rfl).mp hp
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hs
    exact ⟨(d,r),by exact_mod_cast hr,hd,le_rfl,hr'.le⟩

theorem arithmetic_jump (r : RealInput.Ordinary) : Measures jump Graph.u := by
  exact (measure_strict (RealInput.finite_order r) Run.oracle).sub (jump_from_lower rational_lower)

theorem arithmetic_levels (r : RealInput.Ordinary) :
    PiTwo (fun p : Threshold => (p.2:ℝ) ≤ p.1.u) ∧
    PiTwo (fun p : Threshold => p.1.u ≤ (p.2:ℝ)) ∧
    PiTwo (fun p : Threshold => p.1.u = (p.2:ℝ)) := by
  have h := arithmetic_jump r
  have hg : PiTwo (fun p : Threshold => (p.2:ℝ) ≤ p.1.u) :=
    (post_two threshold_equal).mpr (h.upper.ext (fun _ => not_le.symm))
  have hl : PiTwo (fun p : Threshold => p.1.u ≤ (p.2:ℝ)) :=
    (post_two threshold_equal).mpr (h.lower.ext (fun _ => not_le.symm))
  exact ⟨hg,hl,(hl.and hg).ext (fun _ => le_antisymm_iff.symm)⟩

end BoundaryDomains.Effective
