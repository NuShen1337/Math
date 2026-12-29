import Statement.Inverse.RewardModel.RewardData
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Turning off the payment register -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem zero_registers (F : Coeff) (d : ℕ) :
    Registers F (0 : Square d) 1 1 :=
  ⟨⟨by simp,by simp⟩,one_mem _,one_mem _,Entries.zero _,Entries.one _,Entries.one _⟩

theorem no_reward (G : Game n q) (d : ℕ) : G.failed (0 : Square d) 1 1 = 0 := by
  simp [Game.failed,answersAt,probe]

end BoundaryDomains.Payment
