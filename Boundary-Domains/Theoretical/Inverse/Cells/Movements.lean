import Theoretical.Inverse.Cells.SwapSign

/-! # Moving the middle involution through the first-row events -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {W : Panels d} {H : Square d} {T : Question d}

theorem Related.flipped_A (h : Related a W) (s : Bool) :
    Near a 19800 (middle W * Reader.flip s (sign (active W .r₁) .fst))
      (Reader.flip (!s) (sign (active W .r₁) .fst) * middle W) := by
  cases s
  · simpa [Reader.flip] using h.through_A
  · simpa [Reader.flip] using h.through_A.neg

theorem Related.first_event (h : Related a W) (s : Bool) :
    Near a 20388 (middle W * event (active W .r₁) .fst s)
      (event (active W .r₁) .fst (!s) * middle W) := by
  rw [(h.resolution .r₁).event_eq,(h.resolution .r₁).event_eq,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  exact (h.through_corner.add (h.flipped_A s)).scale half_norm

theorem Related.second_event (h : Related a W) :
    Near a 4988 (middle W * event (active W .r₁) .snd false)
      (event (active W .r₁) .snd false * middle W) := by
  rw [(h.resolution .r₁).event_eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  exact (h.through_corner.add h.through_B).scale half_norm

theorem Related.through_axis (h : Related a W) (s : Bool) :
    Near a 25376 (middle W * firstAxis W s) (firstAxis W (!s) * middle W) := by
  have hr := h.resolution .r₁
  have ht := (h.first_event s).right (hr.event_proj .snd false).norm_le_one
  have hu := h.second_event.left (hr.event_proj .fst (!s)).norm_le_one
  rw [firstAxis,firstAxis,hr.answer_eq,hr.answer_eq,← Matrix.mul_assoc,Matrix.mul_assoc
    (event _ .fst (!s)) (event _ .snd false)]
  rw [Matrix.mul_assoc (event _ .fst (!s)) (middle W)] at ht
  exact ht.trans hu

theorem Related.swap (h : Related a W) (s : Bool) :
    Near a 25670 (middle W * firstAxis W s * middle W) (firstAxis W (!s)) := by
  have ht := (h.through_axis s).right h.middle_bound
  have hu := h.middle_square.left ((h.resolution .r₁).proj (!s,false)).norm_le_one
  rw [(h.resolution .r₁).answer_right] at hu
  rw [Matrix.mul_assoc (firstAxis W (!s))] at ht
  exact ht.trans hu

end BoundaryDomains.Compiler
