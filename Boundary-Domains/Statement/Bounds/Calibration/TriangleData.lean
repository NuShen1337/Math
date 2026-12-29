import Statement.Bounds.Calibration.StarData

/-! # A finite incidence pattern for a product list -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

abbrev Tri (S : ProductList L J) :=
  {a : (Option J × Option J × Option J) × (L × L × L) //
    a.1.1 ≠ a.1.2.1 ∧ a.1.2.1 ≠ a.1.2.2 ∧ a.1.1 ≠ a.1.2.2 ∧
    relation S a.2.2.1 a.2.1 a.2.2.2}

abbrev Check (S : ProductList L J) := Tri S ⊕ Bool

def origin (S : ProductList L J) : Check S → Option J
  | .inl t => t.val.1.1
  | .inr false => some S.pivot
  | .inr true => none

def branches (S : ProductList L J) : Check S → Option J → Option (Bool × L)
  | .inl t, i => if i = t.val.1.2.1 then some (false,t.val.2.1) else
      if i = t.val.1.2.2 then some (false,t.val.2.2.2) else none
  | .inr false, none => none
  | .inr false, some j => if j = S.pivot then none else some (S.sign j,S.id)
  | .inr true, none => none
  | .inr true, some j => some (false,S.letter j)

def additional (S : ProductList L J) (r : Port (Option J) L) : Check S → Prop
  | .inl t => r.1.val.1 = t.val.1.2.1 ∧ r.1.val.2 = t.val.1.2.2 ∧ r.2 = t.val.2.2.1
  | .inr _ => False

end BoundaryDomains.Bounds.Panels
