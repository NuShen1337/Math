import Theoretical.Bounds.Calibration.UnitLaws
import Theoretical.Bounds.Incidence.StarWeights

/-! # Three active coordinates force the ordered product on their closing edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : ProductList L J} {X : Table L s} {M : Meters (Option J) L s}

theorem triangle_mid (M : Meters (Option J) L s) (t : Tri S) :
    shape (rules S) M (.inl t) (some t.val.1.2.1) = M (arc t.property.1) t.val.2.1 := by
  rw [shape_branch (S := rules S) (j := .inl t) (M := M) (i := t.val.1.2.1)
    (a := t.val.2.1) (σ := false) t.property.1 (by simp [rules,branches])]
  rfl

theorem triangle_last (M : Meters (Option J) L s) (t : Tri S) :
    shape (rules S) M (.inl t) (some t.val.1.2.2) = M (arc t.property.2.2.1) t.val.2.2.2 := by
  rw [shape_branch (S := rules S) (j := .inl t) (M := M) (i := t.val.1.2.2)
    (a := t.val.2.2.2) (σ := false) t.property.2.2.1
      (by simp [rules,branches,Ne.symm t.property.2.1])]
  rfl

theorem triangle_law (h : obeys (rules S) M) {i j k : Option J} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) {a b c : L} (he : relation S a b c) :
    M (arc hjk) a * M (arc hij) b = M (arc hik) c := by
  let t : Tri S := ⟨((i,j,k),(b,a,c)),hij,hjk,hik,he⟩
  have h₁ := h (arc hjk,a) (.inl t) ⟨rfl,rfl,rfl⟩
  change shape (rules S) M (.inl t) (some t.val.1.2.2) =
    M (arc hjk) a * shape (rules S) M (.inl t) (some t.val.1.2.1) at h₁
  rw [triangle_mid,triangle_last] at h₁
  exact h₁.symm

theorem Action.triangles (h : Action F S X) : obeys (rules S) (uniform (Option J) X) := by
  rintro r (t|j) he
  · change r.1.val.1 = t.val.1.2.1 ∧ r.1.val.2 = t.val.1.2.2 ∧ r.2 = t.val.2.2.1 at he
    rw [he.1,he.2.1,he.2.2,triangle_mid,triangle_last]
    exact (h.related t.property.2.2.2).symm
  · exact False.elim he

end BoundaryDomains.Bounds.Panels
