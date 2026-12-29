import Statement.Inverse.AlgebraicInput.IsolatingCodes

/-! # Rational streams of prescribed precision and arithmetic on their samples -/

namespace BoundaryDomains.Bounds.FrameCode

abbrev Sample := ℕ → ℚ

def tolerance (n : ℕ) : ℚ := 1 / (n + 1 : ℚ)

def refineBy (K : ℚ) (n : ℕ) : ℕ := ⌈K*(n+1:ℚ)⌉₊

def firstBound (s : Sample) : ℚ := |s 0| + 1

def lower (s : Sample) (j : ℕ) : ℚ := s j - tolerance j

def difference (s t : Sample) : Sample :=
  fun n => let k := refineBy 2 n; s k - t k

def product (s t : Sample) : Sample :=
  fun n => let k := refineBy (firstBound s + firstBound t + 1) n; s k * t k

def reciprocal (s : Sample) (j : ℕ) : Sample :=
  fun n =>
    let L := lower s j
    (max L (s (refineBy (L^2)⁻¹ n)))⁻¹

def positiveRoot (s : Sample) : Sample :=
  fun n =>
    let k := 2*(n+1)
    (Nat.sqrt ⌊s (k^2) * ((k:ℚ)^2)⌋₊ : ℚ) / k

def Approximates (s : Sample) (x : ℝ) : Prop :=
  ∀ n, |(s n : ℝ) - x| ≤ (tolerance n : ℝ)

end BoundaryDomains.Bounds.FrameCode
