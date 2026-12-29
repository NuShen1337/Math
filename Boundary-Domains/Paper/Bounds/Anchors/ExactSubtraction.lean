import Paper.Bounds.Anchors.GramEquivalence

/-! # The minimum distance dimension equals the anchor dimension plus the Gram minimum -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

theorem minimum_shift {I J : Set ℕ} (h : ∀ m, m ∈ I ↔ B ≤ m ∧ m-B ∈ J)
    (hj : J.Nonempty) : sInf I = B + sInf J := by
  have hm : B + sInf J ∈ I := (h _).mpr ⟨by omega,by
    rw [Nat.add_sub_cancel_left]
    exact Nat.sInf_mem hj⟩
  have hi := (h (sInf I)).mp (Nat.sInf_mem ⟨_,hm⟩)
  exact le_antisymm (Nat.sInf_le hm) (by have := Nat.sInf_le hi.2;omega)

theorem exact_subtraction (A : Chart V B) (s : V → V → Bool × Bool) (hb : 0 < b)
    (u : V → Space n) (hu : ∀ v, ‖u v‖ = 1) (hm : ∀ v w, E v w → ⟪u v,u w⟫_ℝ = M v w)
    (hδ : ∀ v w, E v w → 0 ≤ δ v w) :
    (∀ m, m ∈ pointOrders A b E M (scale b δ) s ↔ B ≤ m ∧ m-B ∈ gramOrders E M δ) ∧
    sInf (pointOrders A b E M (scale b δ) s) = B + sInf (gramOrders E M δ) := by
  have hj : (gramOrders E M δ).Nonempty := by
    refine ⟨n,u,hu,fun v w hv => ?_⟩
    rw [hm v w hv,sub_self,abs_zero]
    exact hδ v w hv
  exact ⟨fun _ => orders_iff _ _ hb,minimum_shift (fun _ => orders_iff _ _ hb) hj⟩

end BoundaryDomains.Bounds.Anchor
