import Theoretical.Inverse.Calibration.IdealPorts
import Theoretical.Inverse.FieldFrames.FieldAxes
import Theoretical.Foundations.Coefficients.PolarRank
import Theoretical.Foundations.Reader.FieldQuestions

/-! # A field-valued unitary for every strict reader -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

theorem polar_zero {A : Square m} (hf : Entries F A) :
    ∃ U : Forms.Frame m, Entries F U.val ∧ ∀ (a : Allowance) (k : ℕ),
      a.method = .split → a.z = 0 → Near a k (Aᴴ*A) 1 → Near a k A U.val := by
  obtain ⟨U,hu,he⟩ := Alignment.polar_rank hf
  refine ⟨U,hu,fun a k ha hz hn => Near.rev ?_⟩
  simp only [Near,small,ha,hz,mul_zero,norm_le_zero_iff,sub_eq_zero] at hn ⊢
  obtain ⟨_,rfl,hr⟩ := hn
  exact ⟨_,rfl,(Nat.cast_le.mpr he).trans hr⟩

theorem middle_entries {W : Panels d} (h : ∀ i, Entries F (W .c₂ i)) :
    Entries F (middle W) := by
  exact field_sign (R := active W .c₂) (fun i => h (.inl i)) _

theorem read_field_ports (W : Panels d) (Z : Axes d m) (i j : Axis) (hz : Orthogonal Z)
    (hf : ∀ i, Entries F (Z i)) (hw : Entries F (middle W)) :
    ∃ U : Forms.Frame m, Entries F U.val ∧ ∀ a : Allowance, a.method = .split → a.z = 0 →
      Related a W → Near a 102680 (spaces Z i) (firstAxis W false) →
      Near a 102680 (spaces Z j) (firstAxis W true) →
      ∀ s, Near a 1200000 (selected W s) (axisGraph Z i j U.val s) := by
  obtain ⟨U,he,hu⟩ := polar_zero (((hf j).star.mul hw).mul (hf i))
  refine ⟨U,he,fun a ha hz₀ h hp hq => ?_⟩
  have hv := hu a _ ha hz₀ (h.compressed hz hp hq)
  exact h.output_pair hp hq (h.axes_unitary hz hp hq (U := U) hv)

end BoundaryDomains.Compiler
