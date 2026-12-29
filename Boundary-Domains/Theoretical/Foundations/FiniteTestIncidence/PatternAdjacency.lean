import Theoretical.Foundations.FiniteTestIncidence.LocalControlCover
import Theoretical.Foundations.FiniteTestIncidence.SharpPieces

/-! # Adjacency by searching only block indices and a fixed finite table -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

variable [Fintype J] [Fintype I]

theorem local_edge (k : J) (w v : Fin (primaryWeight (J × I))) (x y : Address r) :
    globalEdge (batch q r) (location q r j w x) (location q r k v y) ↔
      ∃ l a b, sharpEdge r a b ∧ liftName q r l a = liftName q r j (localName r x) ∧
        liftName q r l b = liftName q r k (localName r y) := by
  unfold globalEdge byOccurrence
  rw [named_location,named_location]
  constructor
  · exact sharp_back q r _ _
  · rintro ⟨l,a,b,hab,ha,hb⟩
    rw [← ha,← hb]
    exact sharp_forward q r l a b hab

end BoundaryDomains.Template
