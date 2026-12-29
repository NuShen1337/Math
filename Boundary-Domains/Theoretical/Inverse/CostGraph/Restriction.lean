import Statement.Inverse.Repair.FrameData
import Statement.Inverse.GraphScore.SharpData
import Theoretical.Inverse.Axes.Representatives

/-! # Restricting a weighted table to the control vertices -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem layout_fits (h : Fits F (setup L).control z P) :
    Fits F (setup L).layout.edge z P := by
  exact ⟨h.proj,h.coeff,fun _ _ he => h.edge _ _ (Or.inl he)⟩

theorem sharp_control {X : Table J d} (h : Fits F (sharpEdge L) z (Sum.elim P X)) :
    Fits F (setup L).control z P := by
  exact ⟨fun i => h.proj (.inl i),fun i => h.coeff (.inl i),
    fun i j he => h.edge (.inl i) (.inl j) he⟩

theorem data_product {X : Table J d} (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (j : J) (i : Axis) (hi : i ≠ 0) : ‖P (otherAxis L j i) * X j‖ ≤ z := by
  exact h.edge (.inl (otherAxis L j i)) (.inr j) (Or.inr ⟨i,hi,rfl⟩)

theorem data_sign {X : Table J d} (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (j : J) : ‖P (Tnode L j) * X j‖ ≤ z := by
  exact h.edge (.inl (Tnode L j)) (.inr j) (Or.inl rfl)

theorem named_optimum [Fintype J] (F : Coeff) (L : J → Row V) (B d : ℕ) (hz : 0 ≤ z) :
    ∃ (P : Table (Node L) d) (X : Table J d), Fits F (sharpEdge L) z (Sum.elim P X) ∧
      score (Sum.elim P X ∘ sharpName L B) = optimum F (sharpGraph L B) d z := by
  obtain ⟨S,hs,he⟩ := weighted_optimum F (sharpEdge L) (sharpName L B) d hz
  have hd : Sum.elim (S ∘ Sum.inl) (S ∘ Sum.inr) = S := funext (by rintro (a|b) <;> rfl)
  refine ⟨S ∘ Sum.inl,S ∘ Sum.inr,?_⟩
  rw [hd]
  exact ⟨hs,he⟩

end BoundaryDomains.Compiler
