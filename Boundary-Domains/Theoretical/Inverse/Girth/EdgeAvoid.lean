import Theoretical.Inverse.Girth.ReturnCycle

/-! # Cuts crossed by a walk and the lower bound for the girth of a forest -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem walk_cut {P : V → Prop} (p : G.Walk x y) (h : P x)
    (he : ∀ a b, G.Adj a b → s(a,b) ∈ p.edges → P a → P b) : P y := by
  induction p with
  | nil => exact h
  | @cons x u y e p ih =>
    exact ih (he x u e (by simp) h) (fun a b hab hm => he a b hab (by simp [hm]))

theorem girth_all_returns (G : SimpleGraph V)
    (hf : ∀ x y, G.Adj x y → ∀ p : G.Walk x y, s(x,y) ∉ p.edges → r ≤ p.length+1) :
    (r:ℕ∞) ≤ G.egirth := by
  apply girth_by_returns (G := ⊥) (by rw [egirth_bot]; exact le_top)
  exact fun x y h _ => hf x y h

end BoundaryDomains.Cubic
