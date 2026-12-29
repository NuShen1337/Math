import Theoretical.Inverse.Payment.ChargeShift

/-! # Payment for a false reward, in the ambient space or a reducing corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem hard_payment {G : Game n q} (hn : 0 < n) (b : Bool)
    (hs : b = false → G.sound D) (hh : IsStarProjection H) (hz : star Z*Z=1)
    (he : H*Z=Z*H) (hp : IsStarProjection P) (h : H*P=P) (hw : star X=X) :
    D.tr P ≤ (if b then D.tr H/n else 0) +
      2*G.hardCost D P Z (fun i => probe P Z X i.val) := by
  let f := fun i : Fin n => probe P Z X i.val
  have ha := shifts_nonneg D P Z n
  have hb := G.local_nonneg D P f
  have hc := clashes_nonneg D f G.cross
  change D.tr P ≤ _ + 2*G.hardCost D P Z f
  unfold Game.hardCost
  cases b
  · have hf := Game.rejected (hs rfl) hp (show Cells P f from probe_cells hp Z hw n)
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith
  · simp only [↓reduceIte]
    linarith [shift_cap D hn hh hz he hp h]

end BoundaryDomains.Payment
