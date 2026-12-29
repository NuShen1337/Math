import Theoretical.Inverse.Cells.Movements
import Theoretical.Inverse.Axes.AxisFrame
import Theoretical.Foundations.Corners.CornerRead

/-! # Polar recovery between the adjusted axes -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {W : Panels d} {a : Allowance}

theorem adj_bound (h : Aᴴ*A = 1) : ‖Aᴴ‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose]
  exact frame_contraction h

theorem Related.compressed (h : Related a W) (hz : Orthogonal Z)
    (hp : Near a 102680 (spaces Z i) (firstAxis W false))
    (hq : Near a 102680 (spaces Z j) (firstAxis W true)) :
    Near a 231030 (((Z j)ᴴ * middle W * Z i)ᴴ * ((Z j)ᴴ * middle W * Z i)) 1 := by
  have hr := (((hq.left h.middle_bound).right h.middle_bound).trans (h.swap true)).trans hp.rev
  have he := (hr.left (adj_bound (hz.iso i))).right (frame_contraction (hz.iso i))
  have hf : (Z i)ᴴ * spaces Z i * Z i = 1 := by
    rw [spaces,plane,← Matrix.mul_assoc,hz.iso,Matrix.one_mul,hz.iso]
  rw [hf] at he
  rw [conjTranspose_mul,conjTranspose_mul,h.middle_star,conjTranspose_conjTranspose]
  simp only [spaces,plane,Matrix.mul_assoc] at he ⊢
  exact he

theorem Related.restrict_middle (h : Related a W) (hz : Orthogonal Z)
    (hp : Near a 102680 (spaces Z i) (firstAxis W false))
    (hq : Near a 102680 (spaces Z j) (firstAxis W true)) :
    Near a 230736 (middle W * firstAxis W false)
      (spaces Z j * middle W * spaces Z i) := by
  have h₀ : IsProjection (firstAxis W false) := (h.resolution .r₁).proj _
  have ht := (h.through_axis false).right h₀.norm_le_one
  rw [Matrix.mul_assoc _ (firstAxis W false),h₀.idem] at ht
  have hu := (hq.rev.right h.middle_bound).mul hp.rev h₀.norm_le_one
    (contraction (hz.clique.proj _).norm_le_one h.middle_bound)
  exact ht.trans hu

theorem Related.axes_unitary (h : Related a W) (hz : Orthogonal Z)
    (hp : Near a 102680 (spaces Z i) (firstAxis W false))
    (hq : Near a 102680 (spaces Z j) (firstAxis W true))
    {U : Forms.Frame m} (hu : Near a 231030 ((Z j)ᴴ * middle W * Z i) U.val) :
    Near a 461766 (middle W * firstAxis W false) (axisMap Z i j U.val) := by
  have he := (hu.left (frame_contraction (hz.iso j))).right (adj_bound (hz.iso i))
  apply (h.restrict_middle hz hp hq).trans (l := 231030)
  simp only [axisMap,spaces,plane,Matrix.mul_assoc] at he ⊢
  exact he

end BoundaryDomains.Compiler
