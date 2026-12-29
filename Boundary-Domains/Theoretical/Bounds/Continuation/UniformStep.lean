import Statement.Bounds.Continuation.StepData
import Mathlib.Analysis.ODE.ExistUnique

/-! # A uniform local existence time on a compact set -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

theorem finite_step {I : Type} (s : Finset I) (ε : I → ℝ) (he : ∀ i, 0 < ε i) :
    ∃ h > (0:ℝ), ∀ i ∈ s, h < ε i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨h,hh,hl⟩ := ih
    refine ⟨min (ε i / 2) h,lt_min (half_pos (he i)) hh,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (he j))
    exact lt_of_le_of_lt (min_le_right _ _) (hl j hj)

theorem uniform_step [CompleteSpace X] (hf : ContDiff ℝ 1 f) (hc : IsCompact K) :
    ∃ h > (0:ℝ), ∀ x ∈ K, ∃ γ : ℝ → X, γ 0 = x ∧
      ∀ t ∈ Icc 0 h, HasDerivAt γ (f (γ t)) t := by
  choose r hr ε he H using fun x : X =>
    (hf.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  obtain ⟨h,hh,hl⟩ := finite_step s ε he
  refine ⟨h,hh,fun x hx => ?_⟩
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hs hx)
  obtain ⟨γ,hγ,hd⟩ := H y x (ball_subset_closedBall hm)
  refine ⟨γ,hγ,fun t ht => hd t ?_⟩
  exact ⟨by linarith [ht.1,he y],by linarith [ht.2,hl y hy]⟩

end BoundaryDomains.Bounds.Continuation
