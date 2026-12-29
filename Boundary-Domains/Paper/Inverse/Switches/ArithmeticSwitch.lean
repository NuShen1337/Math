import Theoretical.Inverse.Switches.ArithmeticPrice

/-! # A switch retaining the rational price and annihilating the complex one -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable [Fintype J]

theorem arithmetic_best (hf : F = .rational ∨ F = .gaussian) (L : J → Expr V) :
    best F (arithmetic L) 0 = best F L 0 := by
  refine le_antisymm (le_best fun d hd => ?_) (le_best fun d hd => ?_)
  · rw [← arithmetic_price hf L hd]
    exact best_le _ _ _ hd
  · rw [arithmetic_price hf L hd]
    exact best_le _ _ _ hd

theorem arithmetic_free (L : J → Expr V) (d : ℕ) :
    price .complex (arithmetic L) d 0 = 0 := by
  obtain ⟨X,hX,he⟩ := arithmetic_zero L d
  exact le_antisymm ((price_le _ _ hX).trans (by simp [numerator,he,badCount_at_zero]))
    (price_nonneg _ _ _ _)

/-- Volume II, Proposition 5.1. Rational inputs cannot save rank with the
extra letter. A scalar circular root turns off the original list. -/
theorem arithmetic_switch (L : J → Expr V) (hx : best .rational L 0 = x) :
    best .rational (arithmetic L) 0 = x ∧ best .complex (arithmetic L) 0 = 0 ∧
      limiting .complex (arithmetic L) = 0 ∧
      ∃ X : Table (Switched V Unit) 1, Feasible .complex X ∧
        ∀ j, eval X (arithmetic L j) = 0 := by
  have hh := le_antisymm ((best_le _ _ _ one_pos).trans_eq (arithmetic_free L 1))
    (best_nonneg _ _ _)
  exact ⟨(arithmetic_best (Or.inl rfl) L).trans hx,hh,limiting_of_strict_zero hh,
    arithmetic_zero L 1⟩

end BoundaryDomains.Program
