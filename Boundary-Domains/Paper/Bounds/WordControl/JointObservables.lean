import Theoretical.Bounds.WordControl.PolynomialError
import Paper.Bounds.JointBudgets.GridSchedule

/-! # A single rounded table controls every specified polynomial -/

noncomputable section
namespace BoundaryDomains.Bounds.Words

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V I J : Type} {d : ℕ} {P T : Table V d} {h z : ℝ}

theorem joint_observables [Fintype V] {E : V → V → Prop}
    (hd : 0 < d) (hh : 0 < h) (ht : h ≤ 1) (hp : Fits .real E z P) :
    ∃ b ≤ JointBudget.allowance (Fintype.card V) d h, ∃ T : Table V d,
      Fits .rational E (z+h/2) T ∧ Clears b T ∧
      (∀ v, (T v).rank = (P v).rank) ∧
      (∀ v, ‖P v - T v‖ ≤ h/16) ∧
      ∀ (I : Type) [Fintype I] (a : I → ℂ) (w : I → List (V × Bool)),
        ‖evaluate P a w - evaluate T a w‖ ≤ h/16 * weight a w ∧
        ‖(evaluate P a w).trace / (d:ℂ) - (evaluate T a w).trace / (d:ℂ)‖ ≤
          h/16 * weight a w := by
  rw [JointBudget.allowance_eq]
  obtain ⟨b,hb,T,hT,hc,hr,he⟩ :=
    GridCost.simultaneous_grid hd (half_pos hh) (by linarith) hp
  have h₁ (v : V) : ‖P v-T v‖ ≤ h/16 := (he v).trans (by linarith)
  exact ⟨b,hb,T,hT,hc,hr,h₁,fun _ _ => polynomial_error hd hp.proj hT.proj h₁⟩

end BoundaryDomains.Bounds.Words
