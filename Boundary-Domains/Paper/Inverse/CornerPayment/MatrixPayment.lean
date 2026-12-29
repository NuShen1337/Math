import Paper.Inverse.CornerPayment.StrictPenalty
import Theoretical.Inverse.CornerPayment.ExtendCharge

/-! # The finite rank bound in every reducing corner and every coefficient field -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)} {D : Scale (Square d)}

theorem finite_corner (he : Covers G e) (hn : 0 < n) (ht : D.tr = matrixTr d)
    (hh : IsStarProjection H) (hz : Between H H Z)
    (hp : IsStarProjection P) (hi : H*P=P) (hw : star X=X)
    (hh' : Entries F H) (hp' : Entries F P) (hz' : Entries F Z) (hw' : Entries F X) :
    D.rk (paid n P Z X) ≤ strict F G.Adj/n * D.tr H + ((n:ℝ)+1)*account D e P Z X := by
  obtain ⟨h₀,h₁⟩ := extend_move hh hz
  have hv := strict_payment he hn ht hh h₀ h₁ hp hi hw hp'
    (hz'.add ((Entries.one _).sub hh')) hw'
  rwa [extend_post hz hp hi,extend_account hz hp hi] at hv

theorem raw_payment (he : Covers G e) (hn : 0 < n) (hd : 0 < d)
    (hh : IsStarProjection H) (hz : Between H H Z)
    (hp : IsStarProjection P) (hi : H*P=P) (hw : star X=X)
    (hh' : Entries F H) (hp' : Entries F P) (hz' : Entries F Z) (hw' : Entries F X) :
    let f := fun i : Fin n => probe P Z X i.val
    let R := (∑ j ∈ (range n).erase 0, (P*Z^j*P).rank) +
      (∑ i, (f i - f i*f i).rank) + ∑ a ∈ e, (f a.1 * f a.2).rank
    ((paid n P Z X).rank:ℝ) ≤ strict F G.Adj/n * H.rank + ((n:ℝ)+1)*R := by
  obtain ⟨D,ht,hr⟩ := matrix_model hd
  have hv := finite_corner he hn ht hh hz hp hi hw hh' hp' hz' hw'
  rw [hr,← D.rank_proj hh,hr] at hv
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < (d:ℝ))).mp
  simpa only [account,shifts,defects,clashes,hr,Nat.cast_add,Nat.cast_sum,
    add_div,Finset.sum_div,mul_div_assoc] using hv

end BoundaryDomains.Payment
