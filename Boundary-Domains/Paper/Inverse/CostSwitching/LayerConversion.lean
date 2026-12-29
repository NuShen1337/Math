import Paper.Inverse.CostSwitching.LayerSum
import Paper.Inverse.JointCosts.CubicComponents

/-! # Preserving endpoint data and positive witnesses through a cubic conversion -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

theorem CostLayer.shift (h : CostLayer L G q u v) (f : WindowTransfer G H (k:ℝ) K ρ) :
    CostLayer L H (q+k) u v := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [f.strict_eq,h.rat,Nat.cast_add]
    ring
  · rw [f.strict_eq,h.analytic,Nat.cast_add]
    ring
  · filter_upwards [positive,small f.radius,(scale_window f.factor).eventually h.cap]
      with z hz hs he
    rw [Nat.cast_add]
    exact (f.sandwich .complex hz.le hs).2.trans (add_le_add he le_rfl)
  obtain ⟨c,hc,he⟩ := h.upper
  refine ⟨c,hc,?_⟩
  filter_upwards [positive,small f.radius,he] with z hz hs ht d hd H'
  rw [Nat.cast_add]
  exact f.build hz.le hs (ht d hd H')

theorem CostLayer.cubic (h : CostLayer L G q u v) (hl : LowerWindow L G q) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (X : SimpleGraph Y) (j : ℕ) (B s : ℝ),
      X.Connected ∧ X.IsRegularOfDegree 3 ∧ r ≤ X.girth ∧
      WindowTransfer G X j B s ∧ CostLayer L X (q+j) u v ∧ LowerWindow L X (q+j) := by
  obtain ⟨Y,i,A,j,B,s,hc,hd,hg,ht,_⟩ := Cubic.cubic_conversion G (le_max_left 3 r)
  exact ⟨Y,i,A,j,B,s,hc,hd,(le_max_right _ _).trans hg,ht,h.shift ht,lower_shift hl ht⟩

end BoundaryDomains.Joint
