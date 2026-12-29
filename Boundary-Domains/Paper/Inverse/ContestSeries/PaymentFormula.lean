import Theoretical.Inverse.ContestSeries.PatternSeries
import Theoretical.Inverse.Timetable.PayoutTail
import Paper.Inverse.GamesInput.FailureBound

/-! # Prefix error estimates for the series of a contest machine -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

open Controller
variable {g : ℕ → Mark} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}

theorem payment_tracks (hr : W.base=radix k) (ht : W.time=T)
    (hl : W.slots=fun i => (L i).slots) (hb : ∀ i, b i=true ↔ B i)
    (hp : 0 < (factor k:ℝ)) (hq : (factor k:ℝ)<1) :
    Tracks W B (proceeds (factor k) T (payments L b)) := by
  have h := payments_unit L b
  have hd : StrictMono T := ht ▸ W.increasing
  intro n
  have he : (W.prefixSum B n:ℝ) =
      ∑ i ∈ range n, payout (factor k) T (payments L b) i := by
    rw [Weights.prefixSum,Rat.cast_sum]
    exact sum_congr rfl (fun i _ => term_payout hr ht hl hb i)
  rw [he,← h.payout_shift hd hp hq n,add_sub_cancel_left]
  refine ⟨tsum_nonneg (fun i => h.payout_nonneg _ _ _),?_⟩
  have hu := h.tail_ratio hd hp hq n
  rwa [Weights.limit,hr,ht,one_div,← inv_pow,← factor_ratio]

end BoundaryDomains.Discount
