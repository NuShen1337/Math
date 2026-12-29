import Theoretical.Inverse.Axes.AxisStack
import Theoretical.Foundations.Reader.AxisColumns

/-! # Translating test edges into exact block equations -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem inject_left (h : Aᴴ*A = 1) (T : Block ℂ m n) : A*T = 0 ↔ T = 0 := by
  constructor
  · intro he
    rw [← Matrix.one_mul T,← h,Matrix.mul_assoc,he,Matrix.mul_zero]
  · intro he
    rw [he,Matrix.mul_zero]

theorem coords_zero (h : Orthogonal Z) (i : Axis) (T : Block ℂ d n) :
    spaces Z i * T = 0 ↔ coord Z T i = 0 := by
  rw [spaces,plane,Matrix.mul_assoc,inject_left (h.iso _)]
  rfl

theorem coords_signed (h : Orthogonal Z) (hj : i ≠ j) (U : Forms.Frame m) (s : Bool)
    (T : Block ℂ d n) :
    axisGraph Z i j U.val s * T = 0 ↔
      coord Z T j = -(Reader.flip s U.val * coord Z T i) := by
  rw [axisGraph,(h.axis_unitary _ _ U).graph_zero (h.clique.orth _ _ hj)]
  have h' : Reader.flip s (axisMap Z i j U.val) * T = Z j * (Reader.flip s U.val * coord Z T i) := by
    cases s <;> simp [axisMap,Reader.flip,coord,Matrix.mul_assoc]
  rw [spaces,plane,Matrix.mul_assoc,h',← Matrix.mul_neg,← sub_eq_zero,← Matrix.mul_sub,
    inject_left (h.iso _),sub_eq_zero]
  rfl

theorem coords_forward (h : Orthogonal Z) (hj : i ≠ j) (U : Forms.Frame m)
    (T : Block ℂ d n) :
    axisGraph Z i j U.val true * T = 0 ↔ coord Z T j = U.val * coord Z T i := by
  rw [coords_signed h hj U]
  simp [Reader.flip]

theorem coords_back (h : Orthogonal Z) (hj : i ≠ j) (U : Forms.Frame m)
    (T : Block ℂ d n) :
    axisGraph Z i j U.val true * T = 0 ↔ coord Z T i = U.valᴴ * coord Z T j := by
  have hu : U.valᴴ * U.val = 1 := U.property.1
  have hv : U.val * U.valᴴ = 1 := U.property.2
  rw [coords_forward h hj U]
  constructor
  · intro he
    rw [he,← Matrix.mul_assoc,hu,Matrix.one_mul]
  · intro he
    rw [he,← Matrix.mul_assoc,hv,Matrix.one_mul]

theorem on_plane (P : Square d) (h : Aᴴ*A = 1) :
    P * plane A = 0 ↔ P * A = 0 := by
  constructor
  · intro he
    have h' : plane A * A = A := by rw [plane,Matrix.mul_assoc,h,Matrix.mul_one]
    rw [← h',← Matrix.mul_assoc,he,Matrix.zero_mul]
  · intro he
    rw [plane,← Matrix.mul_assoc,he,Matrix.zero_mul]

end BoundaryDomains.Compiler
