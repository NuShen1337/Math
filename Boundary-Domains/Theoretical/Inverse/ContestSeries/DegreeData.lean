import Theoretical.Inverse.EffectivePrice.Semicomputable
import Theoretical.Inverse.DiscountCode.PriceDegree
import Theoretical.Inverse.AlgebraicPrice.LiouvilleProof
import Statement.Inverse.DiscountCode.NewPriceData

/-! # One cost has the upper cut, the degree, and the Liouville property -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem price_data (h : Tracks W (interlace E) x) (he : Lists Zero E) (q : ℚ)
    (ht : y=(q:ℝ)-x) (hr : 2 ≤ y ∧ y<3) : Price E y := by
  rw [ht]
  rw [ht] at hr
  exact ⟨hr.1,hr.2,h.upper (interlace_lists he) q,h.interlaced q,
    h.liouville (guaranteed E) q⟩

theorem reflected_degree (h : Price E y) (X : Oracle) :
    Reads X (4-y) ↔ Computes X E := by
  simpa using complementary_reads 4 (h.degree X)

end BoundaryDomains.Discount
