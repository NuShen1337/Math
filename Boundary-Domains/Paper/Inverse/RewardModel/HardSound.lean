import Paper.Inverse.Payment.PayGame
import Theoretical.Inverse.RewardModel.PayIsometry
import Theoretical.Inverse.RewardModel.ProbeAverage

/-! # The sharp coefficient two for ordinary finite matrix ranks -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem hard_bound (hn : 0 < n) (b : Bool) (hs : b = false → G.soundMatrix)
    (hd : 0 < d) (h : Registers F P Z V) :
    (P.rank:ℝ) ≤ (if b then (d:ℝ)/n else 0) + 2 * G.failed P Z V := by
  obtain ⟨D,ht,hr⟩ := matrix_model hd
  have hp := matrix_proj.mpr h.proj
  have hv := hard_payment (D:=D) hn b (fun he => Game.scaled (G:=G) (hs he) hd ht)
    (.one _) h.move.1 (by rw [one_mul,mul_one]) hp (one_mul _) (sensor_star V)
  change D.tr P ≤ _ + 2*G.hardCost D P Z (answersAt P Z V) at hv
  rw [D.unit,← D.rank_proj hp,hr,G.scaled_cost P Z V hr] at hv
  have h₀ : (0:ℝ) < d := by positivity
  refine ((div_le_iff₀ h₀).mp hv).trans_eq ?_
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,zero_add] <;> field_simp

end BoundaryDomains.Payment
