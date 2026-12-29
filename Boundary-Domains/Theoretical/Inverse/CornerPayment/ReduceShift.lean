import Theoretical.Inverse.CornerPayment.CornerCharge

/-! # Extending a corner unitary by the identity off that corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

theorem extend_move (hh : IsStarProjection H) (hz : Between H H Z) :
    star (Z+(1-H))*(Z+(1-H))=1 ∧ H*(Z+(1-H))=(Z+(1-H))*H := by
  have he : star Z*H=star Z := hz.symm.src
  have h₀ : (1-H)*Z=0 := by rw [sub_mul,one_mul,hz.tgt,sub_self]
  constructor
  · rw [star_add,star_sub,star_one,sa hh,add_mul,mul_add,mul_add,hz.left,
      cut_zero he,h₀,Free.sq hh.one_sub]
    abel
  · rw [mul_add,add_mul,hz.src,hz.tgt,hh.one_sub_mul_self,cut_zero (Free.sq hh)]

theorem extend_power (hz : Between H H Z) (hi : H*P=P)
    (i : ℕ) : (Z+(1-H))^i*P=Z^i*P := by
  have hv (j : ℕ) : H*(Z^j*P)=Z^j*P := by
    cases j with
    | zero => simpa using hi
    | succ j => rw [pow_succ',mul_assoc,← mul_assoc H,hz.tgt]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,ih,add_mul,sub_mul,one_mul,hv,sub_self,add_zero,
      pow_succ',mul_assoc]

end BoundaryDomains.Payment
