import Theoretical.Bounds.Density.FixedFirst

/-! # Maximizing one component of a unit vector in the closed orbit -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem maximum_axis (hp : p.Prime) (hm : 0 < m) (hs : 5 ≤ s) (i : Fin s)
    (hx : x ⬝ᵥ x = 1) :
    ∃ A ∈ closure (level p m s), mirror (A *ᵥ x) = mirror (basis i) := by
  let f : Mat s → ℝ := fun A => basis i ⬝ᵥ (A *ᵥ x)
  have hc : Continuous f := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  obtain ⟨A,ha,hb⟩ := (compact_level p m s).exists_isMaxOn
    ⟨1,closed_identity p m s⟩ hc.continuousOn
  have hy : maximizes p m (basis i) (A *ᵥ x) := by
    intro B hB
    rw [mulVec_mulVec]
    exact hb (closed_mul (subset_closure hB) ha)
  have he := maximal_support hp hm hs hy
  set t := (A *ᵥ x) i
  have hn : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 1 := (preserve (closed_rotation ha).1 x x).trans hx
  have ht : t*t = 1 := by
    conv at hn => lhs; rw [he]
    rw [smul_dotProduct,dotProduct_smul,basis_unit,smul_eq_mul,smul_eq_mul,mul_one] at hn
    exact hn
  refine ⟨A,ha,?_⟩
  rw [mirror,mirror,hn,basis_unit,he,smul_vecMulVec,vecMulVec_smul,smul_smul t t,ht,one_smul]

end BoundaryDomains.Bounds.Congruence
