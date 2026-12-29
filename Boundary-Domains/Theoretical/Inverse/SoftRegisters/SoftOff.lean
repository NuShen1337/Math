import Theoretical.Inverse.SoftRegisters.SensorBlock

/-! # An exact zero option in every rational dimension -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem no_soft_reward (G : Game n q) (d : ℕ) : G.ranks (0 : Square d) 1 1 = 0 := by
  have he (a : Fin n × Fin n) : G.cert (0 : Square d) 1 1 a=0 := by
    rw [Game.cert]
    split <;> simp [probe]
  simp [Game.ranks,answersAt,probe,he,errorPair]

end BoundaryDomains.Payment
