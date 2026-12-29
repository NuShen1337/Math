import Statement.Foundations.FiniteDecision.ElevenData
import Paper.Inverse.Paths.GateSheet

/-! # The literal row and edge lists produced by the compiler -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem written_row (g : Gate V) :
    ∃ p : Row V, List.ofFn p.word = g.letters ∧
      ∀ {m : ℕ} (X : Table V m), p.value X = eval X g.term := by
  have hn : 0 < g.letters.length := by cases g <;> simp [Gate.letters]
  have ha (i : Fin g.letters.length) : 0 < (g.letters.get i).length :=
    (one_product g _ (List.get_mem _ i)).1
  have hb : ∑ i : Fin g.letters.length, (g.letters.get i).length ≤ 8 := by
    have he := sum_finite_list (fun l : List (Atom V) => l.length) g.letters
    rw [← show (g.letters.map List.length).sum =
        ∑ i : Fin g.letters.length, (g.letters.get i).length from he]
    cases g <;> simp [Gate.letters]
  refine ⟨⟨_,hn,g.letters.get,ha,hb⟩,List.ofFn_get _,?_⟩
  intro m X
  rw [← row_identity]
  exact (sum_finite_list (signedProduct X) g.letters).symm

theorem written_rows [Fintype J] (f : J → Expr V) :
    ∃ p : Fin (rows f).length → Row (Wires f),
      (∀ j, List.ofFn (p j).word = ((rows f).get j).letters) ∧
      ∀ j, ∀ {m : ℕ} (X : Table (Wires f) m), (p j).value X = eval X (shorten f j) := by
  choose p hp he using fun i : Fin (rows f).length => written_row ((rows f).get i)
  exact ⟨p,hp,he⟩

end BoundaryDomains.FiniteTest
