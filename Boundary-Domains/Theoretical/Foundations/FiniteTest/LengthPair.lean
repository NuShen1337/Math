import Theoretical.Foundations.FiniteTest.LengthSum

/-! # Complex arithmetic and finite sums in the weighted syntax -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {w : ℚ → ℕ} {s i j : ℕ} {a b : Parts}

theorem PartBound.loosen (ha : PartBound w s i a) (h : i ≤ j) : PartBound w s j a :=
  ⟨ha.1.trans (allowance_mono h),ha.2.trans (allowance_mono h)⟩

theorem PartBound.sum (ha : PartBound w s i a) (hb : PartBound w s i b) :
    PartBound w s (i+1) (sum a b) :=
  ⟨plus_weight ha.1 hb.1,plus_weight ha.2 hb.2⟩

theorem PartBound.adj (ha : PartBound w s i a) (h : w (-1) ≤ s) :
    PartBound w s (i+1) (conj a) := by
  refine ⟨ha.1.trans (allowance_mono (Nat.le_succ _)),?_⟩
  have hb := ha.2
  have hl := allowance_min s i
  have hu := allowance_large s i
  simp only [conj,Term.neg,Term.weight]
  omega

theorem PartBound.mul (ha : PartBound w s i a) (hb : PartBound w s i b) (h : w (-1) ≤ s) :
    PartBound w s (i+1) (prod a b) := by
  obtain ⟨ha,hb'⟩ := ha
  obtain ⟨hc,hd⟩ := hb
  have hl := allowance_min s i
  have hu := allowance_large s i
  simp only [PartBound,prod,Term.neg,Term.weight]
  omega

theorem PartBound.gap (ha : PartBound w s i a) (hb : PartBound w s i b) (h : w (-1) ≤ s) :
    ((a.1.gap b.1).plus (a.2.gap b.2)).weight w ≤ allowance s (i+1) := by
  have h₁ := gap_weight h ha.1 hb.1
  have h₂ := gap_weight h ha.2 hb.2
  have hl := allowance_min s i
  have hu := allowance_large s i
  rw [Term.weight]
  omega

theorem parts_total {f : ℕ → Parts} (h : w 0 ≤ s) (hn : n ≤ s)
    (hf : ∀ j < n, PartBound w s i (f j)) : PartBound w s (i+1) (csum n f) :=
  ⟨term_total_weight h hn fun j hj => (hf j hj).1,
   term_total_weight h hn fun j hj => (hf j hj).2⟩

end BoundaryDomains.FiniteTest
