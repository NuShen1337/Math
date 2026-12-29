import Statement.Bounds.Geometry.Definitions

/-! # Metric output readout and signed barycenters -/

noncomputable section
namespace BoundaryDomains.Bounds

variable {ι : Type*} {d p : ℕ}

/-- A weighted vector sum in the actual dimension of the candidate. -/
def bary [Fintype ι] (w : ι → ℝ) (X : ι → Block ℝ d 1) : Block ℝ d 1 :=
  ∑ i, w i • X i

/-- One positive and one negative simplex of size p. -/
def signedWeights (p : ℕ) (γ : ℝ) : Fin p ⊕ Fin p → ℝ
  | .inl _ => 1 / ((p:ℝ)*Real.sqrt γ)
  | .inr _ => -(1 / ((p:ℝ)*Real.sqrt γ))

/-- Exact equality of two squared-distance tables, including the case
where the two labels agree. -/
def SameDistances {m : ℕ} (X Y : ι → Block ℝ d 1) (U V : ι → Block ℝ m 1) : Prop :=
  ∀ i j, energy (U i - V j) = energy (X i - Y j)

/-- The input squared distances in this construction are at most two.
The output uses the same scale, with no contraction on any soft edge. -/
def SoftDistances {m : ℕ} (X Y : ι → Block ℝ d 1) (U V : ι → Block ℝ m 1) (ε : ℝ) : Prop :=
  ∀ i j, energy (X i - Y j) ≤ 2 ∧ energy (X i - Y j) ≤ energy (U i - V j) ∧
    energy (U i - V j) ≤ (1+ε)^2 * energy (X i - Y j)

end BoundaryDomains.Bounds
