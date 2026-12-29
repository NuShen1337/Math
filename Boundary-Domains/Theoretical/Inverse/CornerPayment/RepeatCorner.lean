import Statement.Inverse.CornerPayment.RepeatedGraph
import Theoretical.Foundations.Corners.JoinTables
import Theoretical.Inverse.Dimension.CornerRules

/-! # Filling the other side of a join with copies of the complement -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

theorem corner_join {G : SimpleGraph I} {g : I → R} (hp : IsStarProjection P)
    (hg : Packed G.Adj g) (hi : ∀ i, P*g i=g i) (k m : ℕ) :
    Packed (graphJoin (many k G) (⊥ : SimpleGraph (Fin m))).Adj
      (Sum.elim (fun a => g a.2) (fun _ => 1-P)) := by
  refine ⟨?_,?_⟩
  · rintro (a|a)
    · exact hg.proj _
    · exact hp.one_sub
  · rintro (a|a) (b|b) h
    · exact hg.edge _ _ (join_left.mp h).2
    · exact cut_zero (flip hp (hg.proj _) (hi _))
    · change (1-P)*g b.2=0
      rw [sub_mul,one_mul,hi,sub_self]
    · exact (show False from join_right.mp h).elim

theorem squeeze_join (ha : 0 ≤ x) (hp : 0 ≤ y) (he : y ≤ 1)
    (h : ∀ k m : ℕ, k*z + m*(1-y) ≤ max (k*x) (m:ℝ)) : z ≤ x*y := by
  by_contra! hg
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(z-x*y))
  have h₀ : 1 < (k:ℝ)*(z-x*y) := (div_lt_iff₀ (by linarith : 0 < z-x*y)).mp hk
  let m := ⌊(k:ℝ)*x⌋₊
  have hm : (m:ℝ) ≤ k*x := Nat.floor_le (by positivity)
  have hn : (k:ℝ)*x < m+1 := Nat.lt_floor_add_one _
  have hv := h k m
  rw [max_eq_left hm] at hv
  linarith [mul_le_mul_of_nonneg_right hn.le (sub_nonneg.mpr he)]

end BoundaryDomains.Payment
