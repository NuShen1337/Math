import Paper.Inverse.StrictBudget.StrictApproximation
import Paper.Inverse.Assembly.Assembly
import Statement.Inverse.DiscountCode.NewPriceData
import Theoretical.Inverse.SeriesDegrees.ReadTotal

/-! # Every oracle bounding strict near-optimal orders computes the second set -/

noncomputable section
namespace BoundaryDomains.Effective

open Filter Topology FiniteTest
open scoped Classical ENat

variable {T : Graph} {X : Oracle} {B : ℕ → ℕ} {E : ℕ → Prop} {j Q : ℕ} {v : ℝ}

theorem bound_computes (hr : RealInput.Ordinary) (hv : Discount.Price E v)
    (ha : T.A = Q-v) (hb : Run X B)
    (h : ∀ᶠ j in atTop, cost .complex T.G.Adj 0 (T.A-(1/2:ℝ)^j) ≤ B j) :
    Computes X E := by
  have ht : Reads X (Q:ℝ) := by
    simpa only [Rat.cast_natCast] using (show Reads X ((Q:ℚ):ℝ) from Measures.const _)
  have he := ht.difference (reads_from_order hr hb h)
  rw [ha,sub_sub_cancel] at he
  exact (hv.degree X).mp he

theorem unbounded_strict_cost (hr : RealInput.Ordinary) (hv : Discount.Price E v)
    (ha : T.A = Q-v) (he : ¬Computes X E) (hb : Run X B) :
    ∃ᶠ j in atTop, (B j:ℕ∞) < cost .complex T.G.Adj 0 (T.A-(1/2:ℝ)^j) := by
  intro h
  exact he (bound_computes hr hv ha hb (h.mono fun _ h' => le_of_not_gt h'))

theorem finite_strict_order (T : Graph) (j : ℕ) :
    ∃ d, Minimum .complex T.G.Adj 0 (T.A-(1/2:ℝ)^j) d := by
  have h : T.A-(1/2:ℝ)^j < T.A := sub_lt_self _ (by positivity)
  obtain ⟨m,hm⟩ := witness_below_envelope (F:=.complex) (E:=T.G.Adj) (z:=0) le_rfl h
  obtain ⟨d,_,hd⟩ := hm.exists_minimum
  exact ⟨d,hd⟩

theorem strict_orders_frequent (hr : RealInput.Ordinary) (hv : Discount.Price E v)
    (ha : T.A = Q-v) (he : ¬Computes X E) (hb : Run X B) :
    ∃ᶠ j in atTop, ∃ d, B j < d ∧ Minimum .complex T.G.Adj 0 (T.A-(1/2:ℝ)^j) d := by
  refine (unbounded_strict_cost hr hv ha he hb).mono ?_
  intro j hj
  obtain ⟨d,hd⟩ := finite_strict_order T j
  rw [hd.eq_cost] at hj
  exact ⟨d,by exact_mod_cast hj,hd⟩

end BoundaryDomains.Effective
