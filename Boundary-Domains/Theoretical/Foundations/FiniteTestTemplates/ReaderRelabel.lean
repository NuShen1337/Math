import Theoretical.Foundations.FiniteTestTemplates.StepPoints
import Statement.Foundations.FiniteTestTemplates.OccurrenceMap

/-! # Reference axes and source names of all occurrences -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (r : Row V) (f : V → W)

theorem pairs_equal {a b : AxisPair} (h : a.src = b.src) (t : a.dst = b.dst) : a = b := by
  cases a
  cases b
  congr

theorem same_way (x : Step r) :
    (renamed r f).way (steps r f x) = r.way x :=
  pairs_equal (same_before _ _ _) (same_axis _ _ _)

theorem same_direction (x : Step r) :
    (renamed r f).directed (steps r f x) = r.directed x := by
  rw [Row.directed,letter_at,reverse_at,same_way,Row.directed]

theorem same_pair (x : Use r) : (renamed r f).copy (uses r f x) = r.copy x :=
  same_direction _ _ _

theorem same_support (x : Use r) :
    (renamed r f).copySupport (uses r f x) = r.copySupport x := by
  rw [Row.copySupport,same_pair,Row.copySupport]

theorem same_var (x : Use r) : (renamed r f).var (uses r f x) = f (r.var x) := by
  simp only [Row.var, show (uses r f x).val = steps r f x.val from rfl,
    letter_at, source_at, Option.get_map]

end BoundaryDomains.Template
