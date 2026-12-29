import Statement.Inverse.Construction.Definitions

/-! # Paths through the new center preserve connectivity -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

omit [Fintype V] in
theorem connected_star (h : G.Connected) (v : V) (k : ℕ) : (attachStar G v k).Connected := by
  let f : G →g attachStar G v k := ⟨Sum.inl,fun ht => ht⟩
  have hl : (attachStar G v k).Adj (.inl v) (.inr none) := rfl
  have hr : ∀ w, (attachStar G v k).Reachable (.inl v) w := by
    rintro (w|(_|i))
    · exact (h.preconnected v w).map f
    · exact hl.reachable
    · have hi : (attachStar G v k).Adj (.inr none) (.inr (some i)) := by simp [attachStar]
      exact hl.reachable.trans hi.reachable
  exact ⟨fun x y => (hr x).symm.trans (hr y)⟩

end BoundaryDomains.Joint
