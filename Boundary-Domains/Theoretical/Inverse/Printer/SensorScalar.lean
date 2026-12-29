import Theoretical.Inverse.Printer.InitialCursor

/-! # Adjoints of the sensor and the common nonzero factor in a question -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem lens_fixed [StarModule ℂ R] (X : R) : star (lens X)=lens X := by
  unfold lens
  rw [scalar_smul,scalar,Algebra.algebraMap_eq_smul_one]
  simp only [star_smul,star_ratCast,star_add,star_star,star_one,add_right_comm]

theorem remove_mass (l : List ℕ) (hx : D.rk (massAt l*X) ≤ y) : D.rk X ≤ y := by
  unfold massAt at hx
  rw [show scalar (dyad l.length)*X=X*scalar (dyad l.length) from
    Algebra.commutes _ _] at hx
  exact drop_scalar (by unfold dyad; positivity) hx

theorem request_question (g : Core → R) (l : List ℕ)
    (h : D.rk (inspect g (.question l)) ≤ y) :
    D.rk (g keyP-sumOf g l) ≤ y := remove_mass l h

end BoundaryDomains.Controller
