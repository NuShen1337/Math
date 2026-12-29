import Theoretical.Inverse.Paths.PathSteps
import Statement.Inverse.Paths.ScriptData

/-! # Edge-by-edge evaluation from the common input -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

theorem on_site (e : I → Axis) (h : Function.Injective e) (Y : I → Square m) (i : I) :
    place e Y (e i) = Y i := by
  have he : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [place,dite_eq_left he,h he.choose_spec]

theorem off_site [Fintype I] (e : I → Axis) (Y : I → Square m) (a : Axis)
    (h : a ∉ Finset.univ.image e) : place e Y a = 0 := by
  rw [place,dite_eq_right]
  rintro ⟨j,hj⟩
  exact h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)

variable (p : Row V) (X : Table V m)

theorem Row.trail_at (x : Option (Step p)) :
    p.trail X (p.rooted x) = p.suffix X x := by
  exact on_site p.rooted p.rooted_injective _ x

theorem Row.trail_zero : p.trail X 0 = 1 := by
  exact p.trail_at X none

theorem Row.trail_end (a : Fin p.terms) : p.trail X (p.out a) = product X (p.word a) := by
  exact p.trail_at X (some (p.last a))

theorem Row.trail_off (i : Axis) (hi : i ∉ p.path) : p.trail X i = 0 := by
  exact off_site _ _ _ hi

theorem Row.trail_prev (x : Step p) :
    p.trail X (p.before x) = product X ((p.word x.1).drop (x.2.val+1)) := by
  rw [before,p.trail_at,prev]
  split
  · rfl
  · rename_i hn
    rw [List.drop_eq_nil_of_le (le_of_not_gt hn)]
    rfl

theorem Row.trail_step (x : Step p) :
    p.trail X (p.axis x) = bare X (p.letter x) * p.trail X (p.before x) := by
  rw [p.trail_prev,show p.axis x = p.rooted (some x) from rfl,p.trail_at,suffix,
    List.drop_eq_getElem_cons x.2.isLt]
  rfl

theorem Row.signs_at (a : Fin p.terms) :
    p.signs m (p.out a) = Reader.flip (p.minus a) (1 : Square m) := by
  exact on_site p.out p.out_injective _ a

theorem Row.signs_off (i : Axis) (hi : i ∉ p.ends) : p.signs m i = 0 := by
  exact off_site _ _ _ hi

end BoundaryDomains.Compiler
