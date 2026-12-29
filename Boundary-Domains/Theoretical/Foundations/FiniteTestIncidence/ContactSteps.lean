import Theoretical.Foundations.FiniteTestIncidence.ContactRefs

/-! # Local contacts at every step and terminal letter -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem step_image (i : I) (x : Step (r i)) :
    (stepPorts r i x).image (liftPort q r j) =
      stepPorts (batch q r) (j,i) (steps (r i) (q.wire j) x) := by
  have he := active_iff (r i) (q.wire j) x
  unfold stepPorts batch
  by_cases h : (source ((r i).letter x)).isSome
  · rw [dite_eq_left h,dite_eq_left (he.mp h),Finset.image_singleton]
    rfl
  · rw [dite_eq_right h,dite_eq_right (mt he.mpr h),cross_image]
    rw [same_before,same_axis]

theorem end_image (i : I) (a : Fin (r i).terms) :
    (endPorts r i a).image (liftPort q r j) = endPorts (batch q r) (j,i) a := by
  unfold endPorts
  simp only [cross_image]
  change _ = cross _ ((renamed (r i) (q.wire j)).out (r i).start)
    ((renamed (r i) (q.wire j)).out a)
      (!((renamed (r i) (q.wire j)).minus a ^^
        (renamed (r i) (q.wire j)).minus (r i).start))
  simp only [same_end,same_minus]

end BoundaryDomains.Template
