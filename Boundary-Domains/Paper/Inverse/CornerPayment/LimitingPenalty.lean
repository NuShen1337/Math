import Theoretical.Inverse.CornerPayment.ExtendCharge
import Paper.Inverse.CornerPayment.JoinPressure

/-! # The same corner estimate for support traces -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

open Filter Topology

theorem product_corner (he : Covers G e) (hn : 0 < n) {w : Ultrafilter ℕ}
    (hw : (w : Filter ℕ) ≤ atTop) {D : Scale (Tracial.Product w)}
    (ht : ∀ a, D.tr a=(Tracial.tau w a).re) {P H Z X : Tracial.Product w}
    (hh : IsStarProjection H) (hz : Between H H Z)
    (hp : IsStarProjection P) (hi : H*P=P) (hx : star X=X) :
    D.rk (paid n P Z X) ≤ soft .complex G.Adj/n * D.tr H + ((n:ℝ)+1)*account D e P Z X := by
  obtain ⟨h₀,h₁⟩ := extend_move hh hz
  obtain ⟨ha,hb,hc⟩ := graph_range G .complex
  have hv := corner_payment (closed_all D) he hn hh h₀ h₁ hp hi hx
    (fun _ => Subring.mem_top _) (ha.trans hb) hc
    (fun _ hg hy _ => soft_corner hw ht hp hg hy)
  rwa [extend_post hz hp hi,extend_account hz hp hi] at hv

end BoundaryDomains.Payment
