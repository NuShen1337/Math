import Paper.Inverse.JointCosts.JoinComponents
import Paper.Inverse.Cubic.CubicConversion

/-! # Shifting a component through the cubic conversion -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem near_shift (h : NearStrict G) (f : WindowTransfer G H (k:ℝ) K ρ) :
    NearStrict H := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,hi,?_⟩
  filter_upwards [he] with n hn F
  rw [f.strict_eq,add_sub_right_comm]
  exact f.build le_rfl f.radius.le (hn F)

theorem component_shift (h : Component L G q u v) (f : WindowTransfer G H (k:ℝ) K ρ) :
    Component L H (q+k) u v := by
  refine ⟨?_,?_,?_,?_,near_shift h.near f⟩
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

theorem lower_shift (h : LowerWindow L G q) (f : WindowTransfer G H (k:ℝ) K ρ) :
    LowerWindow L H (q+k) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c/K,div_pos hc f.factor,?_⟩
  filter_upwards [positive,small f.radius,(scale_window f.factor).eventually he]
    with z hz hs ht D hd
  rw [Nat.cast_add] at hd
  obtain ⟨d,h₁,rfl,h₂⟩ := ht D (f.read hz.le hs hd)
  refine ⟨d,h₁,rfl,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ f.factor,mul_comm z]
  exact h₂

theorem regularize (r : ℕ) (h : Component L G q u v) (hl : LowerWindow L G q) :
    ∃ (Y : Type) (_ : Fintype Y) (X : SimpleGraph Y) (j : ℕ) (B s : ℝ),
      X.Connected ∧ X.IsRegularOfDegree 3 ∧ r ≤ X.girth ∧
      WindowTransfer G X j B s ∧ Component L X (q+j) u v ∧ LowerWindow L X (q+j) := by
  obtain ⟨Y,i,A,j,B,s,hc,hd,hg,ht,_⟩ := Cubic.cubic_conversion G (le_max_left 3 r)
  exact ⟨Y,i,A,j,B,s,hc,hd,(le_max_right _ _).trans hg,ht,component_shift h ht,lower_shift hl ht⟩

end BoundaryDomains.Joint
