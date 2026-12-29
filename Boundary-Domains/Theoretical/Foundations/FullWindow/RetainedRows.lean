import Theoretical.Foundations.FullWindow.WideRecovery
import Theoretical.Foundations.FullWindow.ProjectionBalance
import Theoretical.Foundations.GameLoss.RowEnergy

/-! # Preserving zero answers while repairing the surviving ones -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem repair_support {U : Table (Fin n) d} {u : Finset (Fin n)}
    (h : Controlled u U z) (ho : ∀ a ∉ u, U a = 0)
    (hz : 0 ≤ z) (hs : u.card ≤ b) (ht : ((b:ℝ)-1)*z < 1) :
    ∃ V : Table (Fin n) d, Clique V ∧ (∀ a, (V a).rank = (U a).rank) ∧
      (∀ a, ‖(1-V a)*U a‖^2 ≤ 2*(((b:ℝ)-1)*z)^2) ∧ ∀ a ∉ u, V a = 0 := by
  obtain ⟨W,hw⟩ := h.wide_repair hz hs ht
  let V : Table (Fin n) d := fun a => if a ∈ u then W a else 0
  have h₁ (a) (ha : a ∈ u) : V a = W a := ite_eq_left ha
  have h₀ (a) (ha : a ∉ u) : V a = 0 := ite_eq_right ha
  refine ⟨V,⟨?_,?_⟩,?_,?_,h₀⟩
  · intro a
    by_cases ha : a ∈ u
    · rw [h₁ a ha]
      exact hw.proj a ha
    · rw [h₀ a ha]
      exact projection_zero _
  · intro a c hac
    by_cases ha : a ∈ u
    · by_cases hc : c ∈ u
      · rw [h₁ a ha,h₁ c hc,hw.orth a ha c hc hac]
      · rw [h₀ c hc,Matrix.mul_zero]
    · rw [h₀ a ha,Matrix.zero_mul]
  · intro a
    by_cases ha : a ∈ u
    · rw [h₁ a ha,hw.ranks a ha]
    · rw [h₀ a ha,ho a ha]
  · intro a
    by_cases ha : a ∈ u
    · rw [h₁ a ha]
      exact hw.error a ha
    · rw [ho a ha,Matrix.mul_zero,norm_zero]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity

theorem repaired_distance (hp : IsProjection P) (hq : IsProjection Q)
    (hr : Q.rank = P.rank) (ht : 0 ≤ t) (he : ‖(1-Q)*P‖^2 ≤ 2*t^2) :
    ‖Q-P‖ ≤ 2*t := by
  nlinarith [two_sided_distance hp hq hr]

end BoundaryDomains.Saturation
