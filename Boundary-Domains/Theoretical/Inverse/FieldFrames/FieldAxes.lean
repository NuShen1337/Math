import Theoretical.Inverse.Axes.AxisStack
import Theoretical.Foundations.Coefficients.EntryAlgebra
import Statement.Inverse.Compiler.LayoutData
import Statement.Foundations.Reader.JointData

/-! # Giving the four active coordinates compatible field bases -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem standard_entries (F : Coeff) (m : ℕ) (i : Axis) : Entries F (standard m i) := by
  intro a b
  rw [standard,Matrix.of_apply]
  split
  · exact F.one
  · exact F.zero

theorem spaces_entries (hz : ∀ i, Entries F (Z i)) (i : Axis) :
    Entries F (spaces Z i) := by
  exact (hz i).mul (hz i).star

theorem bases_entries (p : AxisPair) (h : Orthogonal Z) (hz : ∀ i, Entries F (Z i))
    (U : Forms.Frame m) (hu : Entries F U.val) :
    ∃ A : Answer → Block ℂ d m, Bases (spaces Z ∘ p.place ∘ Sum.inl) A ∧
      (∀ a, Entries F (A a)) ∧ A (true,false) = axisMap Z p.src p.dst U.val * A (false,false) := by
  let A : Answer → Block ℂ d m := fun a =>
    if a = (true,false) then Z p.dst * U.val else Z (p.place (.inl a))
  have hu₁ : U.valᴴ * U.val = 1 := U.property.1
  have hu₂ : U.val * U.valᴴ = 1 := U.property.2
  refine ⟨A,⟨fun i => ?_,fun i => ?_⟩,fun i => ?_,?_⟩
  · unfold A
    split
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Z p.dst)ᴴ,h.iso,Matrix.one_mul,hu₁]
    · exact h.iso _
  · unfold A
    split
    · subst i
      rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (Z p.dst),hu₂,Matrix.mul_one]
      rfl
    · rfl
  · unfold A
    split
    · exact (hz _).mul hu
    · exact hz _
  · change Z p.dst * U.val = Z p.dst * U.val * (Z p.src)ᴴ * Z p.src
    rw [Matrix.mul_assoc,h.iso,Matrix.mul_one]

theorem private_field {A : Block ℂ (11*m) m} (h : Aᴴ*A = 1) (ha : Entries F A) :
    ∃ Z : Axes (11*m) m, Orthogonal Z ∧ (∀ i, Entries F (Z i)) ∧ Z 0 = A := by
  have he := ((standard_orthogonal m).iso 0).trans h.symm
  obtain ⟨U,hu,he⟩ := Alignment.align (standard_entries F m 0) ha he
  exact ⟨_,(standard_orthogonal m).move U,fun i => Coeff.product hu (standard_entries F m i),he⟩

end BoundaryDomains.Compiler
