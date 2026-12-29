import Theoretical.Inverse.CostSwitching.WindowSoft
import Paper.Inverse.OrderWindow.CostAtZero
import Paper.Inverse.Assembly.Joint

/-! # Positive-window attainment and the limiting value in each field -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

theorem CostLayer.interval (h : CostLayer L G q u v) (hf : ProfileLaw L G q a b) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff, envelope F G.Adj z = q := by
  filter_upwards [h.cap,positive] with z he hz F
  obtain ⟨_,hd,P,hp,hs⟩ := attainable hf F hz
  exact le_antisymm ((envelope_to_complex F _ hz.le).trans he) (hs.trans (hp.le_envelope hd))

theorem CostLayer.all_soft (h : CostLayer L G q u v) (hf : ProfileLaw L G q a b)
    (F : Coeff) : soft F G.Adj = q := by
  obtain ⟨z,hz,he⟩ := (positive.and (h.interval hf)).exists
  refine le_antisymm ((soft_le_envelope F G.Adj hz).trans_eq (he F)) (le_soft fun t ht => ?_)
  obtain ⟨_,hi,P,hp,hs⟩ := attainable hf F ht
  exact hs.trans (hp.le_envelope hi)

end BoundaryDomains.Joint
