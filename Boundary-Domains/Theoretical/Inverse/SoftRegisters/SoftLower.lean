import Theoretical.Inverse.SoftRegisters.PositionCodes
import Theoretical.Inverse.SoftReward.PaidLimit
import Theoretical.Inverse.RewardModel.PayIsometry
import Theoretical.Inverse.RewardModel.ProbeAverage

/-! # The actual rational-test list on arbitrary complex assignments -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem soft_register_bound (hn : 0 < n) (b : Bool) (hs : b=false → G.soundMatrix)
    (hd : 0 < d) (h : Registers F P Z V) :
    (P.rank:ℝ) ≤ (if b then (d:ℝ)/G.len else 0) + 4*G.ranks P Z V := by
  obtain ⟨D,ht,hr⟩ := matrix_model hd
  have hv := soft_bound (G:=G) ht b (fun e => Game.scaled (hs e) hd ht) hn h.move.1
    (matrix_proj.mpr h.proj) (probe_cells (matrix_proj.mpr h.proj) Z (sensor_star V) n)
    (G.cert P Z V)
  have he : shifts D P Z G.len +
      G.softCost D (tau n) P (answersAt P Z V) (G.cert P Z V) = (G.ranks P Z V:ℝ)/d := by
    simp only [Game.softCost,Game.localCost,shifts,defects,clashes,Game.sums,
      Game.ranks,hr,Nat.cast_add,Nat.cast_sum,add_div,Finset.sum_div]
  rw [← D.rank_proj (matrix_proj.mpr h.proj),hr] at hv
  have hv' : (P.rank:ℝ)/d ≤ (if b then 1/(G.len:ℝ) else 0) + 4*((G.ranks P Z V:ℝ)/d) :=
    he ▸ hv
  have hm := G.len_pos hn
  refine ((div_le_iff₀ (by positivity : 0 < (d:ℝ))).mp hv').trans_eq ?_
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,zero_add] <;> field_simp

end BoundaryDomains.Payment
