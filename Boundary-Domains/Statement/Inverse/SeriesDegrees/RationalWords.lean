import Statement.Inverse.SeriesGraph.OneSeries

/-! # A finite list of rational certificates encoded by one number -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Controller Finset

def dropCode (u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 => (dropCode u i).unpair.2

def wordEntry (u i : ℕ) : ℚ := read (dropCode u i).unpair.1

def wordValue (u n : ℕ) : ℚ := ∑ j ∈ range n, wordEntry u j

end BoundaryDomains.Effective
