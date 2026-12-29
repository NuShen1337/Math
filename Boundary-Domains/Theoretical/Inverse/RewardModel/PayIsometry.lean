import Statement.Inverse.RewardModel.RewardData
import Theoretical.Inverse.MatrixDimension.MatrixModel

/-! # Passing between trace loss and the finite game soundness inequality -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem Game.scaled (hs : G.soundMatrix) (hd : 0 < d) {D : Scale (Square d)}
    (ht : D.tr = matrixTr d) : G.sound D := by
  intro P g hp hg
  have he := (div_le_div_of_nonneg_right (hs d P g hp hg)
    (show 0 ≤ (d:ℝ) by positivity))
  rw [Game.loss,Game.holes,ht,matrix_tr hp]
  simp only [matrix_tr (hg.proj _)]
  simp only [add_div,Finset.sum_div,sub_div] at he
  rw [div_right_comm] at he
  exact he

theorem Game.scaled_cost (G : Game n q) (P Z V : Square d) {D : Scale (Square d)}
    (hr : ∀ X, D.rk X = (X.rank:ℝ)/d) :
    G.hardCost D P Z (answersAt P Z V) = (G.failed P Z V:ℝ)/d := by
  simp only [Game.hardCost,Game.localCost,shifts,defects,clashes,Game.sums,
    Game.failed,hr,Nat.cast_add,Nat.cast_sum,add_div,Finset.sum_div]

end BoundaryDomains.Payment
