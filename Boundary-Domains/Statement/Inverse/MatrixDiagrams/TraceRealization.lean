import Statement.Inverse.MatrixDiagrams.CoordinateError

/-! # Bounded representatives of a trace-preserving embedding -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

/-- Every relation is imposed modulo the ideal of vanishing normalized
Hilbert--Schmidt norm. The trace of a class is the limit of normalized
matrix traces. The coordinate order may vary over any index set. -/
structure MatrixEmbedding [Ring R] [StarRing R] [Algebra ℂ R] (τ : R → ℂ) where
  index : Type
  w : Ultrafilter index
  dim : index → ℕ
  positive : ∀ᶠ i in (w : Filter index), 0 < dim i
  value : R → ∀ i, Square (dim i)
  bounded : ∀ r, ∃ b : ℝ, ∀ i, ‖value r i‖ ≤ b
  scalar : ∀ z : ℂ, negligible w (D:=dim) (fun i => value (algebraMap ℂ R z) i - z • (1 : Square (dim i)))
  add : ∀ r s, negligible w (D:=dim) (fun i => value (r+s) i - (value r i + value s i))
  mul : ∀ r s, negligible w (D:=dim) (fun i => value (r*s) i - value r i * value s i)
  adj : ∀ r, negligible w (D:=dim) (fun i => value (star r) i - (value r i)ᴴ)
  injective : ∀ r, negligible w (D:=dim) (value r) → r = 0
  trace : ∀ r, Tendsto (fun i => (value r i).trace / dim i) (w : Filter index) (𝓝 (τ r))

end BoundaryDomains.RankRing
