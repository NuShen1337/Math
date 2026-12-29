import Statement.Foundations.Experiments.FamilyData

/-! # Two witnesses at each integer cost -/

noncomputable section
namespace BoundaryDomains.Tickets

open Filter Topology

variable {lo hi : ℕ → ℝ} {m n d : ℕ} {z t : ℝ}

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

def offers (lo hi : ℕ → ℝ) : Measurements (Bool × ℕ) where
  cost p := p.2 + 1
  error p := if p.1 then radius p.2 else 0
  score p := if p.1 then hi p.2 else lo p.2

def value (lo hi : ℕ → ℝ) (d : ℕ) (z : ℝ) : ℝ :=
  if radius d ≤ z then hi d else lo d

def growing (n : ℕ) : ℝ := 1 - radius n

/-- Exact offers at costs one and two. The remaining offers cost one and
have errors 1/(n+1), for all n. -/
def two_caps : Measurements (Bool × ℕ) where
  cost p := if p.1 ∨ p.2 = 0 then 1 else 2
  error p := if p.1 then radius p.2 else 0
  score p := if p.1 ∨ 0 < p.2 then 1 else 0

end BoundaryDomains.Tickets
