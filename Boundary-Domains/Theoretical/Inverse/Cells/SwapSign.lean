import Theoretical.Inverse.Cells.ColumnProducts

/-! # Anticommutation and commutation on the repaired first row -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {W : Panels d} {H : Square d} {T : Question d}

theorem Related.through_A (h : Related a W) :
    Near a 19800 (middle W * sign (active W .r₁) .fst)
      (-(sign (active W .r₁) .fst * middle W)) := by
  have h₁ := h.BH.mul h.GD
    (Gauge.contraction (h.bound _ _) (h.bound _ _)) h.middle_bound
  have h₂ := (h.HG.left (h.bound .r₁ .snd)).right (h.bound .r₂ .fst)
  rw [Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc (sign _ .snd) (sign _ .pair),
    (h.resolution .r₁).second_third,Matrix.mul_assoc (sign _ .fst) (sign _ .pair),
    (h.resolution .r₂).third_first] at h₂
  rw [Matrix.mul_assoc (sign _ .snd) (sign _ .snd) (_ * _),
    ← Matrix.mul_assoc (sign _ .snd) (sign _ .fst),← Matrix.mul_assoc] at h₁
  exact (h₁.rev.trans h₂).trans (h.matchE.left (h.bound .r₁ .fst)).neg

theorem Related.through_B (h : Related a W) :
    Near a 4400 (middle W * sign (active W .r₁) .snd)
      (sign (active W .r₁) .snd * middle W) := by
  have hl := h.matchB.left h.middle_bound
  have hr := h.matchB.right h.middle_bound
  rw [middle,(h.resolution .c₂).sign_comm] at hl
  exact hl.trans hr.rev

theorem Related.through_corner (h : Related a W) :
    Near a 588 (middle W * sector W .r₁) (sector W .r₁ * middle W) := by
  have hl := (h.corners .r₁ .c₂).left h.middle_bound
  have hr := (h.corners .r₁ .c₂).right h.middle_bound
  rw [middle,(h.resolution .c₂).sign_right] at hl
  rw [middle,(h.resolution .c₂).sign_left] at hr
  exact hl.trans hr.rev

end BoundaryDomains.Compiler
