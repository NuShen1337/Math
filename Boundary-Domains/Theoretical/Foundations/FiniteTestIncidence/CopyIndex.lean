import Statement.Foundations.FiniteTestIncidence.LocalIndex
import Theoretical.Foundations.FiniteTestTemplates.ReaderRelabel

/-! # Equality, coverage and labels of copied occurrences -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem copy_injective : Function.Injective (liftCopy q r j) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have hab : a = b := congrArg (fun z => z.1.2) h
  subst b
  have he := Sigma.mk.inj h
  have hu : uses (r a) (q.wire j) x = uses (r a) (q.wire j) y := eq_of_heq he.2
  rw [(uses _ _).injective hu]

theorem same_copy (k : J) (x y : Copies r) :
    liftCopy q r j x = liftCopy q r k y ↔ j = k ∧ x = y := by
  constructor
  · intro h
    have hj : j = k := congrArg (fun z => z.1.1) h
    subst k
    exact ⟨rfl,copy_injective q r j h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem every_copy (x : Copies (batch q r)) : ∃ j y, liftCopy q r j y = x := by
  obtain ⟨⟨j,i⟩,x⟩ := x
  obtain ⟨a,rfl⟩ := (uses (r i) (q.wire j)).surjective x
  exact ⟨j,⟨i,a⟩,rfl⟩

theorem copy_pair (x : Copies r) :
    (batch q r (liftCopy q r j x).1).copy (liftCopy q r j x).2 = (r x.1).copy x.2 :=
  same_pair (r x.1) (q.wire j) x.2

theorem copy_var (x : Copies r) :
    (batch q r (liftCopy q r j x).1).var (liftCopy q r j x).2 =
      q.wire j ((r x.1).var x.2) :=
  same_var (r x.1) (q.wire j) x.2

end BoundaryDomains.Template
