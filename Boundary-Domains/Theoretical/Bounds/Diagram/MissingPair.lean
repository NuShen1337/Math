import Theoretical.Bounds.Diagram.PanelSimple

/-! # Deleting precisely the specified undirected edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem edge_deletion (D : Diagram I R K) {u v : K} (h : u ≠ v) (x y : Node I R K) :
    (closedNet D u v).Adj x y ↔ (net D).Adj x y ∨
      (x = test u ∧ y = test v) ∨ (x = test v ∧ y = test u) := by
  simp only [closedNet,net,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne,(e|e)|(e|e)⟩
    · exact Or.inl ⟨hne,Or.inl e⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inl ⟨hne,Or.inr e⟩
    · exact Or.inr (Or.inr e.symm)
  · rintro (⟨hne,h₁|h₁⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨hne,Or.inl (Or.inl h₁)⟩
    · exact ⟨hne,Or.inr (Or.inl h₁)⟩
    · exact ⟨by simp [test,h],Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨by simp [test,h.symm],Or.inr (Or.inr ⟨rfl,rfl⟩)⟩

theorem missing_edge (D : Diagram I R K) (u v : K) : ¬(net D).Adj (test u) (test v) := by
  exact fun h => h.2.elim (tests_apart D u v) (tests_apart D v u)

end BoundaryDomains.Bounds.Panels
