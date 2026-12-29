import Theoretical.Bounds.CongruenceSeries.RealColumns

/-! # Rotation tuples give rational unitary letters -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem embed_unit {A : Mat s} (ha : rotation A) : embedReal A ∈ unitary (Square s) := by
  have h : (embedReal A)ᴴ * embedReal A = 1 := by
    rw [embed_star,← embed_product,ha.1,embed_one]
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem negative_unit (h : M ∈ unitary (Square s)) : -M ∈ unitary (Square s) := by
  constructor
  · rw [star_neg,neg_mul_neg]
    exact h.1
  · rw [star_neg,neg_mul_neg]
    exact h.2

theorem signs_feasible (hp : p.Prime) {f : Letter V b k → Mat s}
    (h : ∀ a, f a ∈ level p m s) : Feasible .rational (signs f) := by
  intro i
  have hu := embed_unit (h i).1
  have hr := embed_rational hp (h i).2.1
  unfold signs
  split
  · exact ⟨negative_unit hu,hr.neg⟩
  · exact ⟨hu,hr⟩

end BoundaryDomains.Bounds.Capacity
