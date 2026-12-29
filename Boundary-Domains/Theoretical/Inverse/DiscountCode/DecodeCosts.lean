import Theoretical.Inverse.DiscountCode.PartialComputation
import Theoretical.Foundations.OracleValues.ReadBasic

/-! # The real and the sequence of bits compute each other -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Tracks.read_iff (h : Tracks W B x) : Reads X x ↔ Computes X B := by
  constructor
  · intro hx
    obtain ⟨a,hr,ha⟩ := Reads.name.mp hx
    exact (W.read_next hr Run.id (h.recover hr ha)).ext (h.decode ha)
  intro hb
  exact Reads.name.mpr ⟨_,W.run_sum hb,h.approx⟩

theorem read_sub (q : ℚ) : Reads X ((q:ℝ)-x) ↔ Reads X x := by
  constructor
  · intro h
    have hs : Reads X ((q:ℝ)-((q:ℝ)-x)) := (Measures.const q).sub h
    simpa using hs
  exact fun h => (Measures.const q).sub h

theorem Tracks.price_reads (h : Tracks W B x) (q : ℚ) :
    Reads X ((q:ℝ)-x) ↔ Computes X B := by
  exact (read_sub q).trans h.read_iff

end BoundaryDomains.Discount
