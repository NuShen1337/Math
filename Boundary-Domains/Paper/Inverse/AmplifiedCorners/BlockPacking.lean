import Paper.Inverse.AmplifiedCorners.QuotientImage
import Theoretical.Inverse.FactorDimension.FactorModel
import Paper.Inverse.CornerPayment.JoinPressure

/-! # The soft packing bound in an amplified corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Filter Tracial
open scoped Classical

variable {k n : ℕ} {w : Ultrafilter ℕ} {G : SimpleGraph (Fin n)}

theorem amplified_soft (hk : 0 < k) (hw : (w : Filter ℕ) ≤ atTop)
    {D : Scale (Matrix (Fin k) (Fin k) (Tracial.Product w))}
    (ht : ∀ a, D.tr a = (matrixTrace (Tracial.tau w) (Fin k) a).re)
    {P : Matrix (Fin k) (Fin k) (Tracial.Product w)}
    (hp : IsStarProjection P)
    {g : Fin n → Matrix (Fin k) (Fin k) (Tracial.Product w)}
    (hg : Packed G.Adj g) (hi : ∀ i, P*g i=g i) :
    ∑ i, D.tr (g i) ≤ soft .complex G.Adj * D.tr P := by
  obtain ⟨v,hv,f,h₀,hm,hs,hf⟩ := Blocks.image_map hk hw
  obtain ⟨D',hD',_⟩ := factor_model (fixed_factor v hv)
  have he (x) : D'.tr (f x) = D.tr x := by rw [hD',hf,ht]
  have h (x) (hx : IsStarProjection x) : IsStarProjection (f x) := by
    exact ⟨show f x*f x=f x by rw [← hm,sq hx],show star (f x)=f x by rw [← hs,sa hx]⟩
  have hh : Packed G.Adj (fun i => f (g i)) :=
    ⟨fun i => h _ (hg.proj i),fun i j e => by rw [← hm,hg.edge _ _ e,h₀]⟩
  have hq := soft_corner hv hD' (h _ hp) hh (fun i => by rw [← hm,hi])
  simpa only [he] using hq

end BoundaryDomains.Payment
