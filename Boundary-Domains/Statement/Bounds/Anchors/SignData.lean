import Statement.Bounds.Anchors.AnchorData

/-! # A finite space of sign words and its two-sided exponential weight -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

abbrev Word (L : ℕ) := Fin L → Bool

def correlation (x y : Word L) := ∑ i, sign (x i) * sign (y i)

def potential (u : ℝ) (x y : Word L) :=
  Real.exp (u * correlation x y) + Real.exp (-u * correlation x y)

def width (n : ℕ) (u : ℝ) := ⌈4 * Real.log (2+n) / u^2⌉₊ + 1

end BoundaryDomains.Bounds.Anchor
