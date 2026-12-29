import Theoretical.Bounds.PrimitivePrice.GaussLinear

/-! # Contribution of the leading coefficient at each finite place -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

theorem local_contribution [Fintype ι] {c : ℕ} {x : ι → K}
    (v : FinitePlace K) (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom K) = C (c:K) * ∏ i, (X - C (x i))) :
    (∏ i, max (v (x i)) 1) = (v (c:K))⁻¹ := by
  have h := primitive_gauss v hp
  rw [he,gaussNorm_mul (nonarch_place v) zero_lt_one,gaussNorm_C,gauss_product] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

end BoundaryDomains.Bounds.LogPotential
