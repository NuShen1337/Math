import Theoretical.Inverse.CornerPayment.ReduceShift

/-! # Neither the slot readings nor the posted matrix see the extension -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

theorem probe_factor (hp : IsStarProjection P) (Z X : R) (i : ℕ) :
    probe P Z X i = star (Z^i*P)*X*(Z^i*P) := by
  rw [probe,star_mul,sa hp]
  simp only [mul_assoc]

theorem extend_probe (hz : Between H H Z) (hp : IsStarProjection P) (hi : H*P=P)
    (X : R) (i : ℕ) : probe P (Z+(1-H)) X i = probe P Z X i := by
  rw [probe_factor hp,probe_factor hp,extend_power hz hi]

theorem extend_post (hz : Between H H Z) (hp : IsStarProjection P) (hi : H*P=P)
    (X : R) (n : ℕ) : paid n P (Z+(1-H)) X = paid n P Z X := by
  have hc (U : R) (i : ℕ) : U^i * probe P U X i * star (U^i) =
      (U^i*P)*probe P U X i*star (U^i*P) := by
    have ht : probe P U X i * P=probe P U X i := by rw [probe,mul_assoc,Free.sq hp]
    have hx : P*probe P U X i=probe P U X i := by rw [probe,← mul_assoc,← mul_assoc,Free.sq hp]
    rw [star_mul,sa hp,mul_assoc (U^i) P,hx,← mul_assoc _ P,mul_assoc _ (probe _ _ _ _) P,ht]
  unfold paid posted
  refine sum_congr rfl fun i _ => ?_
  rw [hc,hc Z,extend_power hz hi,extend_probe hz hp hi]

end BoundaryDomains.Payment
