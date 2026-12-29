import Theoretical.Inverse.Paths.Trajectory
import Theoretical.Inverse.Paths.LetterSigns
import Theoretical.Inverse.Axes.AxisScale

/-! # Normalizing both supports, including repeated final words -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (p : Row V) {X : Table V m}

theorem Row.sign_link (a b : Fin p.terms) :
    p.signs m (p.out b) = Reader.flip (p.minus b ^^ p.minus a) (p.signs m (p.out a)) := by
  rw [p.signs_at,p.signs_at]
  cases p.minus a <;> cases p.minus b <;> simp [Reader.flip]

theorem Row.signs_unitary (hi : i ∈ p.ends) : p.signs m i ∈ unitary (Square m) := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  rw [p.signs_at]
  exact signed_unitary _

theorem Row.trail_unitary (hx : Feasible F X) (hi : i ∈ p.path) :
    p.trail X i ∈ unitary (Square m) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  rw [p.trail_at]
  cases x with
  | none => exact one_mem _
  | some x => exact product_unitary hx _

theorem Row.path_nonempty : p.path.Nonempty := by
  exact ⟨_,p.mem_path none⟩

theorem Row.ends_nonempty : p.ends.Nonempty := by
  exact ⟨_,p.mem_ends p.start⟩

theorem Row.trail_iso (h : Orthogonal Z) (hx : Feasible F X) :
    (p.trailCol Z X)ᴴ * p.trailCol Z X = 1 := by
  exact normalized_stack h p.path p.path_nonempty _ (fun _ => p.trail_unitary hx)
    (p.trail_off X)

theorem Row.sign_iso (h : Orthogonal Z) :
    (p.signCol Z)ᴴ * p.signCol Z = 1 := by
  exact normalized_stack h p.ends p.ends_nonempty _ (fun _ => p.signs_unitary)
    p.signs_off

end BoundaryDomains.Compiler
