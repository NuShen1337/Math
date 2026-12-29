import Statement.Inverse.Compiler.LayoutData

/-! # The original clique and the twenty fresh labels -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem first_block (p : AxisPair) (X : Axis → V) (Y : NewAnswer → V) :
    combine p X Y ∘ Reader.block .r₁ = X ∘ p.place := by
  funext i
  rcases i with (a|i)
  · simp [combine,Reader.block]
  · rfl

theorem combining (p : AxisPair) (X : Axis → V) (T : Reader.Vertex → V)
    (he : T ∘ Reader.block .r₁ = X ∘ p.place) : combine p X (fresh T) = T := by
  funext i
  rcases i with (⟨s,a⟩|i)
  · by_cases hs : s = .r₁
    · subst s
      exact (congrFun he (.inl a)).symm
    · simp only [combine,dite_eq_right hs,fresh]
  · exact (congrFun he (.inr i)).symm

theorem combine_map (p : AxisPair) (X : Axis → V) (Y : NewAnswer → V) (f : V → W) :
    f ∘ combine p X Y = combine p (f ∘ X) (f ∘ Y) := by
  funext i
  rcases i with (⟨s,a⟩|i)
  · simp only [combine,Function.comp_apply]
    split <;> rfl
  · rfl

theorem chosen_output (p : AxisPair) (X : Axis → V) (Y : NewAnswer → V) (s : Bool) :
    combine p X Y (.inl (.c₂,false,s)) = output Y s := by
  rfl

theorem combine_other (p : AxisPair) (X : Axis → V) (Y : NewAnswer → V) (q : Extra)
    (a : Answer) : combine p X Y (.inl (q.1,a)) = Y (q,a) := by
  rw [combine,dite_eq_right q.2]

end BoundaryDomains.Compiler
