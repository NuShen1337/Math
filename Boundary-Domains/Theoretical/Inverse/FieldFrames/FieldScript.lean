import Theoretical.Inverse.FieldFrames.FieldAxes
import Statement.Inverse.TestGraphs.ColumnData

/-! # Every unnormalized test column is defined over its input field -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

theorem bare_entries {X : Table V m} (h : ∀ v, Entries F (X v)) (a : Atom V) :
    Entries F (bare X a) := by
  unfold bare
  split
  · exact Entries.one F
  · split
    · exact (h _).star
    · exact h _

theorem product_entries {X : Table V m} (h : ∀ v, Entries F (X v)) (w : List (Atom V)) :
    Entries F (product X w) := by
  induction w with
  | nil => exact Entries.one F
  | cons a w ih => exact (bare_entries h a).mul ih

theorem Row.trail_entries (p : Row V) {X : Table V m} (h : ∀ v, Entries F (X v)) (i : Axis) :
    Entries F (p.trail X i) := by
  have hs (x) : Entries F (p.suffix X x) := by
    cases x
    · exact Entries.one F
    · exact product_entries h _
  unfold trail place
  split
  · exact hs _
  · exact Entries.zero F

theorem Row.sign_entries (p : Row V) (F : Coeff) (m : ℕ) (i : Axis) :
    Entries F (p.signs m i) := by
  unfold signs place
  split
  · simp only [Reader.flip]
    split
    · exact (Entries.one F).neg
    · exact Entries.one F
  · exact Entries.zero F

variable (L : J → Row V) {U : V → Forms.Frame m}

theorem load_entries (h : ∀ v, Entries F (U v).val) (r : Core L) :
    Entries F (loadReader L U r).val := by
  rcases r with r|v|x
  · exact Entries.one F
  · exact h v
  · exact h _

theorem script_entries (h : ∀ v, Entries F (U v).val) (u : Trial L) (i : Axis) :
    Entries F (script L U u i) := by
  rcases u with u|x|⟨j,_|_⟩
  · rw [script,three]
    split
    · exact Entries.one F
    · exact Entries.zero F
  · rw [script,four]
    split
    · split
      · exact h _
      · exact Entries.one F
    · exact Entries.zero F
  · exact (L j).trail_entries (X := tuple U) h i
  · exact (L j).sign_entries F m i

theorem stack_entries (h : ∀ v, Entries F (U v).val) (hz : ∀ i, Entries F (Z i))
    (u : Trial L) : Entries F (stack Z (script L U u)) := by
  exact Entries.sum _ (fun i _ => (hz i).mul (script_entries L h u i))

end BoundaryDomains.Compiler
