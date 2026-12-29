import Paper.Inverse.JointCosts.JoinComponents
import Statement.Inverse.CostSwitching.SwitchCosts

/-! # Synchronizing witnesses only at positive tolerances -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

theorem CostLayer.add (h : CostLayer L G q u v) (g : CostLayer L H k a b) :
    CostLayer L (G ⊕g H) (q+k) (u+a) (v+b) := by
  refine ⟨?_,?_,?_,upper_sum h.upper g.upper⟩
  · rw [strict_sum,h.rat,g.rat,Nat.cast_add]
    ring
  · rw [strict_sum,h.analytic,g.analytic,Nat.cast_add]
    ring
  filter_upwards [positive,h.cap,g.cap] with z hz ha hb
  rw [envelope_sum _ _ _ hz.le,Nat.cast_add]
  exact add_le_add ha hb

theorem CostLayer.lower (h : CostLayer L G q u v) (g : CostLayer L H k a b)
    (hl : LowerWindow L H k) : LowerWindow L (G ⊕g H) (q+k) := by
  obtain ⟨c,hc,he⟩ := hl
  refine ⟨c,hc,?_⟩
  filter_upwards [h.cap,g.cap,he] with z ha hb hs D hD
  rw [Nat.cast_add] at hD
  exact hs D ((full_sum_iff ha hb).mp hD).2

theorem Component.layer (h : Component L G q u v) : CostLayer L G q u v :=
  ⟨h.rat,h.analytic,h.cap,h.upper⟩

end BoundaryDomains.Joint
