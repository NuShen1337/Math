import Theoretical.Inverse.Processor.RegisterRanks

/-! # Exact rank of the projection repair -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset
open scoped Classical

variable {R : Type} [Ring R] [StarRing R]

theorem support_rank_identity (D : Scale R) (X Y : R) :
    D.rk (D.rs X * Y) = D.rk (X*Y) := by
  refine le_antisymm (support_product D _ _) ?_
  have h := D.rank_mul X (D.rs X*Y)
  rwa [← mul_assoc,D.fixed] at h

theorem correction_identity (D : Scale R) (X : R) :
    D.rk (X-D.rs X) = D.rk (D.rs X*(star X-1)) ∧
    D.rk (D.rs X*(star X-1)) = D.rk (X*star X-X) := by
  constructor
  · rw [mul_sub,mul_one,← D.rank_star (D.rs X * star X-D.rs X),
      star_sub,star_mul,star_star,sa (D.proj _),D.fixed]
  rw [support_rank_identity,mul_sub,mul_one]

end BoundaryDomains.Controller
