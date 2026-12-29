import Theoretical.Inverse.SoftReward.CostSummed

/-! # A four-rank charge without any consistency assumption on the slack blocks -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

variable {D : Scale (Square d)}

theorem soft_bound (ht : D.tr = matrixTr d) (b : Bool) (hs : b=false → G.sound D)
    (hn : 0 < n) (hz : star Z*Z=1) (hp : IsStarProjection P)
    {f : Fin n → Square d} (h : Cells P f) (C : Fin n × Fin n → Square d) :
    D.tr P ≤ (if b then 1/(G.len:ℝ) else 0) +
      4*(shifts D P Z G.len + G.softCost D (tau n) P f C) := by
  have ha := shifts_nonneg D P Z G.len
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,zero_add]
    linarith [Game.soft_rejected (G:=G) (hs rfl) ht hp h C]
  · have hv := shift_cap D (show 0 < G.len by unfold Game.len; omega) (.one _) hz
      (by rw [one_mul,mul_one]) hp (one_mul _)
    rw [D.unit] at hv
    have hc : 0 ≤ G.softCost D (tau n) P f C :=
      add_nonneg (G.local_nonneg D P f) (sum_nonneg fun _ _ => D.rank_nonneg _)
    simp only [↓reduceIte]
    linarith

end BoundaryDomains.Payment
