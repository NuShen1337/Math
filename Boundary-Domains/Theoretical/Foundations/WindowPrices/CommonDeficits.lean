import Statement.Foundations.WindowPrices.WitnessLoss
import Theoretical.Foundations.Costs.Penalty
import Theoretical.Foundations.Costs.CountRules

/-! # Counting singular values in the interval open at zero and closed at the positive window -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ}

theorem deficit_nonnegative (E : V → V → Prop) {P : Table V d} (hp : ∀ v, IsProjection (P v))
    {z : ℝ} (hz : 0 ≤ z) : 0 ≤ deficit E P z := by
  exact sub_nonneg.mpr ((spectral_penalty E d hz).2 ⟨P,hp,rfl⟩)

theorem band_count (E : V → V → Prop) (P : Table V d) {z : ℝ} (hz : 0 ≤ z) :
    violations E P z ≤ violations E P 0 := by
  unfold violations
  apply sum_le_sum
  intro v _
  apply sum_le_sum
  intro u _
  split
  · exact badCount_mono _ le_rfl hz
  · exact le_rfl

theorem deficit_identity (E : V → V → Prop) (P : Table V d) {z : ℝ} (hz : 0 ≤ z) :
    optimum .complex E d z - optimum .complex E d 0 =
      (↑(violations E P 0 - violations E P z) : ℝ)/d + deficit E P z - deficit E P 0 := by
  rw [Nat.cast_sub (band_count E P hz),sub_div]
  unfold deficit
  ring

theorem common_bounds (E : V → V → Prop) {P : Table V d} (hp : ∀ v, IsProjection (P v))
    {z : ℝ} (hz : 0 ≤ z) :
    let b := (↑(violations E P 0 - violations E P z) : ℝ)/d
    let g := optimum .complex E d z - optimum .complex E d 0
    (deficit E P z = 0 → g ≤ b) ∧ (deficit E P 0 = 0 → b ≤ g) ∧
      (g = b ↔ deficit E P z = deficit E P 0) := by
  dsimp only
  rw [deficit_identity E P hz]
  have h₀ := deficit_nonnegative E hp le_rfl
  have h₁ := deficit_nonnegative E hp hz
  constructor
  · intro ht
    linarith
  constructor
  · intro ht
    linarith
  constructor <;> intro ht <;> linarith

end BoundaryDomains.Pricing
