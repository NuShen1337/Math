import Statement.Inverse.GraphScore.LightData

/-! # Exactly one private zeroth axis is changed per occurrence -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

theorem cut_w (j : J) : cutW L P X (Wnode L j) = X j := by
  simp [Wnode,Wsite,testSite,rail,cutW]

theorem cut_t (j : J) : cutW L P X (Tnode L j) = P (Tnode L j) := by
  rfl

theorem cut_other (t : Option (Trial L)) (i : Axis) (hi : i ≠ 0) :
    cutW L P X (rail t i) = P (rail t i) := by
  rcases t with _|u|v|⟨j,_|_⟩ <;> simp [rail,cutW,hi]

theorem cut_fresh (r : Hold (Core L) (Trial L)) (a : NewAnswer) :
    cutW L P X (arm r a) = P (arm r a) := by
  rfl

theorem cut_cases (v : Node L) :
    cutW L P X v = P v ∨ ∃ j, v = Wnode L j ∧ cutW L P X v = X j := by
  rcases v with ⟨t,i⟩|⟨r,a⟩
  · by_cases hi : i = 0
    · subst i
      rcases t with _|u|x|⟨j,_|_⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨j,rfl,cut_w L P X j⟩
      · exact Or.inl rfl
    · exact Or.inl (cut_other L P X _ _ hi)
  · exact Or.inl (cut_fresh L P X _ _)

end BoundaryDomains.Compiler
