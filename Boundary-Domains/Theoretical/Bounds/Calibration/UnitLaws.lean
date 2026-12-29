import Statement.Bounds.Calibration.Commands

/-! # Every solution represents products, including both unit laws -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : ProductList L J} {X : Table L s}

theorem relation_left (S : ProductList L J) (a : L) : relation S S.id a a := by
  exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem relation_right (S : ProductList L J) (a : L) : relation S a S.id a := by
  exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem Action.related (h : Action F S X) {a b c : L} (he : relation S a b c) :
    X a * X b = X c := by
  rcases he with h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.product _ _ _ h'
  · rw [h.unit,one_mul]
  · rw [h.unit,mul_one]

theorem Action.feasible (h : Action F S X) : Program.Feasible F X := by
  exact fun i => ⟨h.basis i,h.field i⟩

end BoundaryDomains.Bounds.Panels
