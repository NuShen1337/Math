import Statement.Foundations.FiniteDecision.InvPresentation

/-! # Transport of the elementary equations along algebra maps -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {R S : Type} [Ring R] [Ring S]

theorem Clause.push {x : V → R} {y : V → S} {a : Clause V} (φ : R →+* S)
    (h : ∀ i, φ (x i) = y i) (e : a.holds x) : a.holds y := by
  cases a <;> simp only [Clause.holds] at *
  all_goals simpa only [map_one,map_add,map_mul,h] using congrArg φ e

theorem Clause.pull {x : V → R} {y : V → S} {a : Clause V} (φ : R →+* S)
    (hinj : Function.Injective φ) (h : ∀ i, φ (x i) = y i) (e : a.holds y) : a.holds x := by
  cases a <;> simp only [Clause.holds] at *
  all_goals apply hinj;simpa only [map_one,map_add,map_mul,h]

variable [Algebra ℂ R] [Algebra ℂ S]

theorem map_affine (φ : R →ₐ[ℂ] S) (x y : R) :
    φ (affine x y) = affine (φ x) (φ y) := by
  simp only [affine,map_add,map_mul,AlgHom.commutes]

end BoundaryDomains.FiniteTest
