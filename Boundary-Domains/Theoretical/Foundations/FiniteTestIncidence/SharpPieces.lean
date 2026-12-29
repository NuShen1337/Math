import Theoretical.Foundations.FiniteTestIncidence.ControlPieces

/-! # Data edges and the complete local edge test -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem sharp_forward (x y : NamedSharp r) (h : sharpEdge r x y) :
    sharpEdge (batch q r) (liftName q r j x) (liftName q r j y) := by
  rcases x with a|i
  · rcases y with b|k
    · exact control_forward q r j a b h
    · rcases h with rfl|⟨i,hi,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,hi,rfl⟩
  · exact False.elim h

theorem sharp_back (x y : NamedSharp (batch q r)) (h : sharpEdge (batch q r) x y) :
    ∃ j a b, sharpEdge r a b ∧ liftName q r j a = x ∧ liftName q r j b = y := by
  rcases x with a|i
  · rcases y with b|⟨j,k⟩
    · obtain ⟨j,a,b,hab,ha,hb⟩ := control_back q r a b h
      exact ⟨j,.inl a,.inl b,hab,congrArg Sum.inl ha,congrArg Sum.inl hb⟩
    · rcases h with rfl|⟨i,hi,rfl⟩
      · exact ⟨j,.inl (Tnode r k),.inr k,Or.inl rfl,rfl,rfl⟩
      · exact ⟨j,.inl (otherAxis r k i),.inr k,Or.inr ⟨i,hi,rfl⟩,rfl,rfl⟩
  · exact False.elim h

end BoundaryDomains.Template
