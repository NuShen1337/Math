import Theoretical.Inverse.Cells.CellContacts

/-! # Row and column readings of the nine named positions -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {W : Panels d} {H : Square d} {T : Question d}

theorem Related.matchA (h : Related a W) :
    Near a 2200 (sign (active W .r₁) .fst) (sign (active W .c₁) .fst) := by
  exact h.change (c := ⟨.r₁,.fst,.c₁,.fst⟩) (by simp [contacts])

theorem Related.matchB (h : Related a W) :
    Near a 2200 (sign (active W .r₁) .snd) (sign (active W .c₂) .fst) := by
  exact h.change (c := ⟨.r₁,.snd,.c₂,.fst⟩) (by simp [contacts])

theorem Related.matchC (h : Related a W) :
    Near a 2200 (sign (active W .r₁) .pair) (sign (active W .c₃) .fst) := by
  exact h.change (c := ⟨.r₁,.pair,.c₃,.fst⟩) (by simp [contacts])

theorem Related.matchD (h : Related a W) :
    Near a 2200 (sign (active W .r₂) .fst) (sign (active W .c₁) .snd) := by
  exact h.change (c := ⟨.r₂,.fst,.c₁,.snd⟩) (by simp [contacts])

theorem Related.matchE (h : Related a W) :
    Near a 2200 (sign (active W .r₂) .snd) (sign (active W .c₂) .snd) := by
  exact h.change (c := ⟨.r₂,.snd,.c₂,.snd⟩) (by simp [contacts])

theorem Related.matchF (h : Related a W) :
    Near a 2200 (sign (active W .r₂) .pair) (sign (active W .c₃) .snd) := by
  exact h.change (c := ⟨.r₂,.pair,.c₃,.snd⟩) (by simp [contacts])

theorem Related.matchG (h : Related a W) :
    Near a 2200 (sign (active W .r₃) .fst) (sign (active W .c₁) .pair) := by
  exact h.change (c := ⟨.r₃,.fst,.c₁,.pair⟩) (by simp [contacts])

theorem Related.matchH (h : Related a W) :
    Near a 2200 (sign (active W .r₃) .snd) (sign (active W .c₂) .pair) := by
  exact h.change (c := ⟨.r₃,.snd,.c₂,.pair⟩) (by simp [contacts])

theorem Related.matchI (h : Related a W) :
    Near a 2200 (sign (active W .r₃) .pair) (sign (active W .c₃) .odd) := by
  exact h.change (c := ⟨.r₃,.pair,.c₃,.odd⟩) (by simp [contacts])

end BoundaryDomains.Compiler
