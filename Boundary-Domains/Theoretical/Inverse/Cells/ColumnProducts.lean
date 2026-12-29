import Theoretical.Inverse.Cells.CellVersions
import Theoretical.Inverse.LocalEstimates.LocalPolar

/-! # The three substitutions in the word with four signs -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {W : Panels d} {H : Square d} {T : Question d}

theorem Related.BH (h : Related a W) :
    Near a 4400 (sign (active W .r₁) .snd * sign (active W .r₃) .snd) (middle W) := by
  have ht := h.matchB.mul h.matchH (h.bound _ _) (h.bound _ _)
  rw [(h.resolution .c₂).first_third] at ht
  exact ht

theorem Related.GD (h : Related a W) :
    Near a 6600 (sign (active W .r₃) .fst * sign (active W .r₂) .fst)
      (sign (active W .r₁) .fst) := by
  have ht := h.matchG.mul h.matchD (h.bound _ _) (h.bound _ _)
  rw [(h.resolution .c₁).third_second] at ht
  exact ht.trans h.matchA.rev

theorem Related.HG (h : Related a W) :
    Near a 6600 (sign (active W .r₃) .snd * sign (active W .r₃) .fst)
      (-(sign (active W .r₁) .pair * sign (active W .r₂) .pair)) := by
  have ht := h.matchC.mul h.matchF (h.bound _ _) (h.bound _ _)
  rw [(h.resolution .c₃).pair_sign] at ht
  have he := h.matchI
  rw [odd_sign] at he
  rw [(h.resolution .r₃).sign_comm,(h.resolution .r₃).pair_sign]
  exact he.trans ht.rev.neg

theorem Related.middle_bound (h : Related a W) : ‖middle W‖ ≤ 1 := by
  exact h.bound _ _

theorem Related.middle_star (h : Related a W) : (middle W)ᴴ = middle W := by
  exact (h.resolution _).sign_star _

theorem Related.middle_square (h : Related a W) :
    Near a 294 (middle W * middle W) (sector W .r₁) := by
  rw [middle,(h.resolution _).sign_square]
  exact h.corners _ _

end BoundaryDomains.Compiler
