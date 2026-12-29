import Statement.Inverse.Paths.ScriptData
import Paper.Inverse.Shortening.GateLength
import Theoretical.Inverse.Words.BundleLaws
import Statement.Inverse.Shortening.ShortData

/-! # Every gate in the shortened program has a row on eight steps -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

theorem gate_row (g : Gate V) :
    ∃ p : Row V, ∀ {m : ℕ} (X : Table V m), p.value X = eval X g.term := by
  have hn : 0 < g.letters.length := by cases g <;> simp [Gate.letters]
  have ha (i : Fin g.letters.length) : 0 < (g.letters.get i).length :=
    (one_product g _ (List.get_mem _ i)).1
  have hb : ∑ i : Fin g.letters.length, (g.letters.get i).length ≤ 8 := by
    have he := sum_finite_list (fun l : List (Atom V) => l.length) g.letters
    rw [← show (g.letters.map List.length).sum =
        ∑ i : Fin g.letters.length, (g.letters.get i).length from he]
    cases g <;> simp [Gate.letters]
  refine ⟨⟨_,hn,g.letters.get,ha,hb⟩,?_⟩
  intro m X
  rw [← row_identity]
  exact (sum_finite_list (signedProduct X) g.letters).symm

theorem gate_rows (L : List (Gate V)) :
    ∃ p : Fin L.length → Row V, ∀ j, ∀ {m : ℕ} (X : Table V m),
      (p j).value X = eval X (gateList L j) := by
  choose p hp using fun j : Fin L.length => gate_row (L.get j)
  exact ⟨p,hp⟩

theorem short_rows [Fintype J] (L : J → Expr V) :
    ∃ p : Fin (rows L).length → Row (Wires L), ∀ j, ∀ {m : ℕ} (X : Table (Wires L) m),
      (p j).value X = eval X (shorten L j) := by
  exact gate_rows (rows L)

end BoundaryDomains.Compiler
