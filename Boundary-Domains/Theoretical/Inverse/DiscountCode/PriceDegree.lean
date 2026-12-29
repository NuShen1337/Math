import Theoretical.Inverse.DiscountCode.InterlaceBits
import Theoretical.Inverse.DiscountCode.DecodeCosts

/-! # Interlacing leaves precisely the degree of the original set -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Tracks.interlaced (h : Tracks W (interlace E) x) (q : ℚ) (X : Oracle) :
    Reads X ((q:ℝ)-x) ↔ Computes X E := by
  exact (h.price_reads q).trans interlace_decides

theorem complementary_reads (q : ℚ) (h : Reads X x ↔ Computes X E) :
    Reads X ((q:ℝ)-x) ↔ Computes X E := by
  exact (read_sub _).trans h

end BoundaryDomains.Discount
