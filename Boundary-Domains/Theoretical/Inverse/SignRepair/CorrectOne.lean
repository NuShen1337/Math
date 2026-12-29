import Theoretical.Inverse.SignRepair.RoundSign
import Theoretical.Inverse.SignRepair.MeanBounds

/-! # An exact relation to the pivot with a quadratic rounding cost -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem correct_one [NeZero d] (ha : Symmetry 1 A) (hb : Symmetry 1 B)
    (h : ‖residual s A B‖ ≤ δ) (ht : δ ≤ 1) :
    ∃ C : Square d, Symmetry 1 C ∧ ‖mean s A B - C‖ ≤ (δ/2)^2 ∧
      (A*B = phase s • (B*A) → C = B) ∧
      ∀ (X : Square d) (u : Bool),
        X*mean s A B = phase u • (mean s A B * X) → X*C = phase u • (C*X) := by
  by_cases he : A*B = phase s • (B*A)
  · rw [mean_fixed ha he]
    exact ⟨B,hb,by simp [sq_nonneg],fun _ => rfl,fun _ _ hh => hh⟩
  have hz := (norm_nonneg _).trans h
  have hl : (δ/2)^2 < 1 := by nlinarith
  obtain ⟨C,hc,hd,hs⟩ := round_sign (mean_star s ha hb) (average_deficit ha hb h) hl
  exact ⟨C,hc,hd,fun h' => (he h').elim,hs⟩

theorem residual_distance (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hD : ‖D‖ ≤ 1)
    (s : Bool) :
    ‖residual s A B - residual s C D‖ ≤ 2*(‖A-C‖ + ‖B-D‖) := by
  rw [residual,residual,sub_sub_sub_comm,← smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,phase_norm,one_mul]
  linarith [mul_control (A := A) (D := D) hB hC,mul_control (A := B) (D := C) hA hD]

theorem corrected_bound (ha : Symmetry 1 A) (hb : Symmetry 1 B) (hc : Symmetry 1 C)
    (hp : Symmetry 1 P) (hq : Symmetry 1 Q) {u : Bool}
    (h₁ : ‖residual s A B‖ ≤ δ) (h₂ : ‖residual t A C‖ ≤ δ)
    (h₃ : ‖residual u B C‖ ≤ δ) (h₄ : ‖mean s A B-P‖ ≤ (δ/2)^2)
    (h₅ : ‖mean t A C-Q‖ ≤ (δ/2)^2) :
    ‖residual u P Q‖ ≤ δ + 2*δ^2 := by
  have hl := residual_distance (mean_le ha hb s) (mean_le ha hc t) (sign_norm hp) (sign_norm hq) u
  rw [norm_sub_rev] at hl
  have hh := norm_sub_norm_le (residual u P Q) (residual u (mean s A B) (mean t A C))
  linarith [mean_residual ha h₁ h₂ h₃,sq_nonneg δ]

end BoundaryDomains.Pauli
