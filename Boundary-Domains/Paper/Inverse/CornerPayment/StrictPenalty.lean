import Theoretical.Inverse.CornerPayment.ProofTraces
import Theoretical.Inverse.CornerPayment.CornerCharge

/-! # Strict payment on a finite reducing corner, including rational corners -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)} {D : Scale (Square d)}

theorem strict_payment (he : Covers G e) (hn : 0 < n) (ht : D.tr = matrixTr d)
    (hh : IsStarProjection H) (hz : star Z*Z=1) (hc : H*Z=Z*H)
    (hp : IsStarProjection P) (hi : H*P=P) (hw : star X=X)
    (hp' : Entries F P) (hz' : Entries F Z) (hw' : Entries F X) :
    D.rk (paid n P Z X) ≤ strict F G.Adj/n * D.tr H + ((n:ℝ)+1)*account D e P Z X := by
  obtain ⟨L,hL,hf⟩ := entry_subring D F
  obtain ⟨h₀,h₁,h₂⟩ := graph_range G F
  refine corner_payment hL he hn hh hz hc hp hi hw ?_ h₀ (h₁.trans h₂) ?_
  · intro i
    have hu := (hf _).mp (L.pow_mem ((hf _).mpr hz') i.val)
    exact (hf _).mpr ((hp'.mul ((hu.star.mul hw').mul hu)).mul hp')
  · intro g hg hpg hv
    exact matrix_corner ht hp hp' hg hpg (fun i => (hf _).mp (hv i))

end BoundaryDomains.Payment
