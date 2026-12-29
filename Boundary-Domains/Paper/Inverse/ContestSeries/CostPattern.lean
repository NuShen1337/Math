import Theoretical.Inverse.ContestSeries.DegreeData
import Theoretical.Inverse.ContestSeries.CostTranslation
import Paper.Inverse.ContestSeries.PaymentFormula

/-! # Applying the discount estimates to the machine's actual payment dates -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Controller
variable {g : ℕ → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}

theorem price_pattern (he : Lists Zero E) (h : GamePrint g T L) (hr : Run Zero T)
    (hs : Run Zero (fun i => (L i).slots))
    (ht : ∀ i, (i+2)^3*(T i+1) ≤ T (i+1))
    (hb : ∀ i, b i=true ↔ interlace E i)
    (hp : 0 < (factor k:ℝ)) (hq : (factor k:ℝ)<1) :
    Price E (tariff (factor k) T (payments L b)) ∧
    ∃ W : Weights, W.time=T ∧ W.slots=(fun i => (L i).slots) ∧
      tariff (factor k) T (payments L b)=quoted W (interlace E) ((factor k)^2) := by
  obtain ⟨W,hk,hT,hL⟩ := game_weights h hr hs ht k
  have htr := payment_tracks hk hT hL hb hp hq
  have hi := (payments_unit L b).tariff_range h.dates.inc hp hq
  refine ⟨price_data htr he (2+1/(2-(factor k)^2)) ?_ hi,
    W,hT,hL,cost_formula hT hL hb _⟩
  simp [tariff]

end BoundaryDomains.Discount
