import Theoretical.Inverse.CornerPayment.ChargeProbe

/-! # The graph payment inequality for any verified upper bound on the corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

theorem corner_payment (hc : Closed D L) (he : Covers G e) (hn : 0 < n)
    (hh : IsStarProjection H) (hz : star Z*Z=1) (hg : H*Z=Z*H)
    (hp : IsStarProjection P) (hi : H*P=P) (hw : star X=X)
    (hf : ∀ i : Fin n, probe P Z X i.val ∈ L) (ha : 0 ≤ x) (hb : x ≤ n)
    (hc' : ∀ g : Fin n → R, Packed G.Adj g → (∀ i, P*g i=g i) → (∀ i, g i ∈ L) →
      ∑ i, D.tr (g i) ≤ x * D.tr P) :
    D.rk (paid n P Z X) ≤ x/n * D.tr H + ((n:ℝ)+1)*account D e P Z X := by
  let f := fun i : Fin n => probe P Z X i.val
  obtain ⟨g,h₁,h₂,h₃,h₄⟩ := trim_table hc he (probe_cells hp Z hw n) hf
  have hv := hc' g h₁ h₂ h₃
  have hs := shift_cap D hn hh hz hg hp hi
  have hu := mul_le_mul_of_nonneg_left hs ha
  rw [mul_add,← mul_div_assoc,mul_comm x (D.tr H),mul_div_assoc,mul_comm (D.tr H)] at hu
  have hl : ∑ i, D.rk (f i) ≤ ∑ i, D.tr (g i)+defects D f+clashes D f e := h₄
  have hr := shifts_nonneg D P Z n
  have hd := defects_pos D f
  have hj := clashes_nonneg D f e
  refine (paid_le D P Z X n).trans ?_
  change ∑ i, D.rk (f i) ≤ x/n*D.tr H + ((n:ℝ)+1)*(shifts D P Z n+defects D f+clashes D f e)
  linarith [mul_le_mul_of_nonneg_right hb hr,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hd,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hj]

end BoundaryDomains.Payment
