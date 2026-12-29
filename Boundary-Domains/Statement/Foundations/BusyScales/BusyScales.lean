import Statement.Foundations.Busy.StepData

/-! # Program-size changes and the inverse size function -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def paddingScale (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  k + 1 + (Finset.range (2^k)).sup u

def inverseScale (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range n).sup fun k => if paddingScale u k ≤ n then k else 0

def GrowthScale (f : ℕ → ℕ) : Prop :=
  Run Zero f ∧ Monotone f ∧ ∀ k, ∃ n, k ≤ f n

end BoundaryDomains.Effective
