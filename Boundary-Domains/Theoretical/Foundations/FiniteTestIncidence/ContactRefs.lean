import Theoretical.Foundations.FiniteTestIncidence.TrialSupport

/-! # References and the contacts of variable copies -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem cross_image (a b : Axis) (s : Bool) :
    (cross r a b s).image (liftPort q r j) = cross (batch q r) a b s := by
  ext p
  simp only [cross,Finset.mem_image,exists_exists_and_eq_and]
  rfl

theorem ports_image (x : Copies r) :
    (copyPorts r x).image (liftPort q r j) = copyPorts (batch q r) (liftCopy q r j x) := by
  simp only [copyPorts,Finset.image_union,Finset.image_insert,Finset.image_singleton,
    copy_pair,copy_var,cross_image]
  ext p
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  rfl

end BoundaryDomains.Template
