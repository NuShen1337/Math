import Theoretical.Inverse.Payment.WeightedCut
import Theoretical.Inverse.Payment.ShiftPair

/-! # The fraction occupied by the first slot, with all overlap errors charged -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem shift_cap (D : Scale R) (hn : 0 < n) (hh : IsStarProjection H)
    (hz : star Z*Z=1) (he : H*Z=Z*H) (hp : IsStarProjection P) (h : H*P=P) :
    D.tr P ≤ D.tr H/n + shifts D P Z n := by
  have hc : Closed D (⊤ : Subring R) := ⟨fun _ _ => Subring.mem_top _⟩
  obtain ⟨Q,_,hq,hQ,h₀,h₁⟩ := hc.all_cuts hp (Subring.mem_top _)
    ((range n).erase 0) (fun i => P*Z^i) (fun _ => Subring.mem_top _)
  have hv (i) (hi : i ∈ (range n).erase 0) : Q*Z^i*Q=0 := by
    have ht := congrArg (Q * ·) (h₀ i hi)
    rwa [← mul_assoc,← mul_assoc,flip hp hq hQ,mul_zero] at ht
  let Y := fun i : Fin n => Z^i.val*Q*star (Z^i.val)
  have hy : Family Y := carry_family D hz hq hv
  have hx : H*(∑ i, Y i) = ∑ i, Y i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => carry_left he (nest h hQ) _
  have hs := D.le hh (hy.total _) hx
  rw [map_sum,sum_congr rfl (g:=fun _ => D.tr Q) (fun i _ => (carry_rank D hz hq i.val).2),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact h₁.trans (add_le_add ((le_div_iff₀' (by positivity : 0 < (n:ℝ))).mpr hs) le_rfl)

end BoundaryDomains.Payment
