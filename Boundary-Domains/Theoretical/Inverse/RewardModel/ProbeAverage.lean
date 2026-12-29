import Statement.Inverse.RewardModel.RewardData
import Theoretical.Inverse.Matchings.MatchSites
import Theoretical.Foundations.Corners.ResidualVertex

/-! # The sensor and its exact value on a reflection -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem sensor_star (V : Square d) : star (sensor V) = sensor V := by
  rw [star_eq_conjTranspose,sensor,defect]
  simp only [conjTranspose_smul,conjTranspose_sub,conjTranspose_one,
    conjTranspose_conjTranspose,star_div₀,star_one,star_ofNat]
  abel

theorem sensor_sign (hp : IsProjection P) : sensor (Residual.reflect P) = P := by
  have he : -Residual.reflect P = 1-(2:ℂ) • P := by unfold Residual.reflect; module
  rw [sensor,he]
  exact (reflected_defect hp).2

end BoundaryDomains.Payment
