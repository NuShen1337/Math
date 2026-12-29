import Theoretical.Bounds.Calibration.Multiplication

/-! # Triangle equations identify all reference maps once the origin is fixed -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : ProductList L J} {M : Meters (Option J) L s}

theorem origin_ne (i : J) : (none : Option J) ≠ some i := by
  simp

theorem between_outputs (h : obeys (rules S) M)
    (hb : ∀ j, M (arc (origin_ne j)) S.id = 1)
    {i j : J} (e : some i ≠ some j) : M (arc e) S.id = 1 := by
  have g := triangle_law h (origin_ne i) e (origin_ne j)
    (relation_left S S.id)
  rwa [hb i,hb j,mul_one] at g

theorem unit_arcs [Nontrivial J] (h : obeys (rules S) M)
    (hb : ∀ j, M (arc (origin_ne j)) S.id = 1) (p : Arc (Option J)) :
    M p S.id = 1 := by
  obtain ⟨⟨i,j⟩,e⟩ := p
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (e rfl)
    | some j => exact hb j
  | some i =>
    cases j with
    | some j => exact between_outputs h hb e
    | none =>
      obtain ⟨j,hn⟩ := exists_ne i
      have hij : some i ≠ some j := fun he => hn (Option.some.inj he.symm)
      have g := triangle_law h e (origin_ne j) hij (relation_left S S.id)
      rw [hb j,one_mul,between_outputs h hb hij] at g
      exact g

end BoundaryDomains.Bounds.Panels
