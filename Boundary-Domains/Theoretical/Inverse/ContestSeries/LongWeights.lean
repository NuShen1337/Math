import Statement.Inverse.DiscountCode.Weights
import Statement.Inverse.ArenaTransfer.ContestData
import Theoretical.Inverse.Timetable.DiscountFactor

/-! # The integer denominator of each scheduled payment -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Controller
variable {g : ℕ → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}

theorem game_weights (h : GamePrint g T L) (hr : Run Zero T)
    (hl : Run Zero (fun i => (L i).slots))
    (ht : ∀ i, (i+2)^3*(T i+1) ≤ T (i+1)) (k : ℕ) :
    ∃ W : Weights, W.base=radix k ∧ W.time=T ∧ W.slots=fun i => (L i).slots := by
  have hn (i : ℕ) : 0 < (L i).slots := by
    have hi := (L i).nonempty
    unfold Contest.slots Payment.Game.len
    omega
  exact ⟨⟨radix k,T,fun i => (L i).slots,radix_bound k,hn,h.slots,h.dates.inc,ht,hr,hl⟩,
    rfl,rfl,rfl⟩

end BoundaryDomains.Discount
