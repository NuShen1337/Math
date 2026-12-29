import Statement.Inverse.SharedScore.GlobalData
import Theoretical.Inverse.Axes.Representatives

/-! # Representatives for the shared control graph -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

theorem global_optimum (F : Coeff) (L : J → Row V) (d : ℕ) (hz : 0 ≤ z) :
    ∃ (P : Table (Node L) d) (X : Table J d), Fits F (sharpEdge L) z (Sum.elim P X) ∧
      score (Sum.elim P X ∘ globalName L) = optimum F (globalEdge L) d z := by
  obtain ⟨S,hs,he⟩ := weighted_optimum F (sharpEdge L) (globalName L) d hz
  have hd : Sum.elim (S ∘ Sum.inl) (S ∘ Sum.inr) = S := funext (by rintro (a|b) <;> rfl)
  refine ⟨S ∘ Sum.inl,S ∘ Sum.inr,?_⟩
  rw [hd]
  exact ⟨hs,he⟩

end BoundaryDomains.Compiler
