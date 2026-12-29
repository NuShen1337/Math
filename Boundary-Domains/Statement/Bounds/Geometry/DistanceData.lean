import Statement.Bounds.Geometry.Definitions

/-! # Extra coordinates for the one-sided metric window -/

noncomputable section
namespace BoundaryDomains.Bounds

variable {m k : ℕ}

/-- A common vector within each color. Its squared norm is ε/4. -/
def withColor (x : Block ℝ m 1) (i : Fin k) (ε : ℝ) : Block ℝ (m+k) 1 :=
  Matrix.of fun a _ =>
    Fin.append (x.col 0) (fun j => if j = i then Real.sqrt (ε/4) else 0) a

def radialBudget (s Δ : ℕ) (Φ ε : ℝ) : ℕ :=
  ⌈((s * (1 + s * Δ) : ℕ) : ℝ) * (1 + 4 * Φ^2 / ε)⌉₊

end BoundaryDomains.Bounds
