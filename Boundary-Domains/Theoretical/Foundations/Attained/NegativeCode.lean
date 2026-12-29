import Theoretical.Foundations.Attained.PositiveCode

/-! # Recognition of negative clock arcs -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem negative_code (x y : Slot n) :
    (rules n).neg x y ↔ reverseArc n (slotCode n x) (slotCode n y) := by
  constructor
  · rintro (⟨i,j,rfl,rfl,hij⟩|⟨i,j,rfl,rfl⟩|⟨i,rfl,rfl⟩)
    · apply Or.inr
      rw [tick_number,tick_number]
      omega
    · apply Or.inr
      rw [tick_number,mark_number]
      omega
    · exact Or.inl ((positive_code _ _).mp ⟨i,rfl,rfl⟩)
  · rintro (h|⟨hx,hl,hy⟩)
    · exact Or.inr (.inr ((positive_code x y).mpr h))
    let i : Fin (width n) := ⟨(slotCode n x).val,hx⟩
    have hi : x = tick i := (slotCode n).injective (Fin.ext (tick_number i).symm)
    by_cases h : (slotCode n y).val < width n
    · let j : Fin (width n) := ⟨(slotCode n y).val,h⟩
      exact .inl ⟨i,j,hi,(slotCode n).injective (Fin.ext (tick_number j).symm),hl⟩
    · let j : Fin n := ⟨(slotCode n y).val-width n,by omega⟩
      refine .inr (.inl ⟨i,j,hi,(slotCode n).injective (Fin.ext ?_)⟩)
      rw [mark_number]
      dsimp [j]
      omega

end BoundaryDomains.Attained
