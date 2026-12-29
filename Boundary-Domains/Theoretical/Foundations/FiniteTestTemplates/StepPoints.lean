import Theoretical.Foundations.FiniteTestTemplates.StaticNumber
import Theoretical.Foundations.FiniteTestTemplates.LetterMap

/-! # Predecessor and endpoint coordinates are preserved -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (r : Row V) (f : V → W)

theorem same_root (x : Option (Step r)) :
    (renamed r f).rooted (x.map (steps r f)) = r.rooted x := by
  cases x with
  | none => rfl
  | some x => exact same_axis _ _ _

theorem same_before (x : Step r) :
    (renamed r f).before (steps r f x) = r.before x := by
  rw [Row.before,same_prev,same_root,Row.before]

theorem same_end (a : Fin r.terms) :
    (renamed r f).out a = r.out a :=
  same_axis r f (r.last a)

theorem same_path :
    (renamed r f).path = r.path := by
  rw [Row.path,Row.path,← Finset.image_univ_of_surjective
    (Equiv.optionCongr (steps r f)).surjective,Finset.image_image]
  congr 1
  funext x
  exact same_root r f x

theorem same_ends :
    (renamed r f).ends = r.ends := by
  rw [Row.ends,Row.ends]
  exact congrArg (fun h : Fin r.terms → Axis => Finset.univ.image h)
    (show (renamed r f).out = r.out from funext (fun a => same_end r f a))

theorem same_minus (a : Fin r.terms) :
    (renamed r f).minus a = r.minus a :=
  sign_at (r.word a) f

end BoundaryDomains.Template
