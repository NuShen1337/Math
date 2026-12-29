import Theoretical.Inverse.FieldFrames.FieldAxes
import Theoretical.Inverse.Axes.AxisScale
import Theoretical.Inverse.AverageOrders.ScalarOrders
import Theoretical.Inverse.Forms.FactorScalar

/-! # Removing the square root from a private basis -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Factor

theorem field_length (n : ℕ) (hm : copies F ∣ m) :
    ∃ L : Square m, Entries F L ∧ Lᴴ * L = (n:ℂ) • (1 : Square m) := by
  obtain ⟨k,rfl⟩ := hm
  have hn : F.admits (n:ℂ) := by simpa using F.rational_scalar n
  obtain ⟨L,hf,hl⟩ := length_block hn (by exact_mod_cast Nat.zero_le n)
  refine ⟨repeatMap k L,repeat_field k hf,?_⟩
  rw [← repeat_star,← repeat_mul,hl,repeat_scalar]

theorem field_normalized (hm : copies F ∣ m) (hn : 0 < n)
    (ha : Entries F A) (h : (normalized n A)ᴴ * normalized n A = 1) :
    ∃ B : Block ℂ d m, Entries F B ∧ Bᴴ * B = 1 ∧ plane B = plane (normalized n A) := by
  obtain ⟨L,hl,he⟩ := field_length n hm
  have hu := normalize_iso hn he
  have hv := mul_eq_one_comm.mp hu
  refine ⟨normalized n A * normalized n L,?_,?_,?_⟩
  · have hr : (Real.sqrt n:ℂ) * (Real.sqrt n:ℂ) = (n:ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [normalized,normalized,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_inv,hr]
    exact (ha.mul hl).smul (Coeff.inv (by simpa using F.rational_scalar n))
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (normalized n A)ᴴ,h,Matrix.one_mul,hu]
  · rw [plane,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (normalized n A),hv,Matrix.mul_one]
    rfl

theorem private_normalized {A : Block ℂ (11*m) m} (hm : copies F ∣ m) (hn : 0 < n)
    (ha : Entries F A) (h : (normalized n A)ᴴ * normalized n A = 1) :
    ∃ Z : Axes (11*m) m, Orthogonal Z ∧ (∀ i, Entries F (Z i)) ∧
      spaces Z 0 = plane (normalized n A) := by
  obtain ⟨B,hb,hi,he⟩ := field_normalized hm hn ha h
  obtain ⟨Z,hz,hf,ho⟩ := private_field hi hb
  exact ⟨Z,hz,hf,by rw [spaces,ho,he]⟩

end BoundaryDomains.Compiler
