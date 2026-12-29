import Theoretical.Inverse.CornerPayment.ExtendProbe

/-! # The residual charge is unchanged by extending the shift -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

theorem extend_account (hz : Between H H Z) (hp : IsStarProjection P) (hi : H*P=P)
    (D : Scale R) (X : R) (e : Finset (Fin n × Fin n)) :
    account D e P (Z+(1-H)) X = account D e P Z X := by
  have hv : shifts D P (Z+(1-H)) n = shifts D P Z n := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,extend_power hz hi,← mul_assoc]
  simp only [account,hv,extend_probe hz hp hi]

end BoundaryDomains.Payment
