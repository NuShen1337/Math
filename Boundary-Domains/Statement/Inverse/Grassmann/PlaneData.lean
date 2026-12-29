import Statement.Inverse.Phases.GrassData
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # Ordered frames and the integer factors of the Gaussian coefficient -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

open Module

abbrev Frames (K E : Type) [Field K] [AddCommGroup E] [Module K E] (k : ℕ) :=
  {v : Fin k → E // LinearIndependent K v}

def frameSpan {E : Type} [AddCommGroup E] [Module K E] (v : Frames K E k) :
    Plane K E k :=
  ⟨Submodule.span K (Set.range v.val),(finrank_span_eq_card v.property).trans (Fintype.card_fin k)⟩

def columns (q n k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (q^n-q^i)

def reduced (q n k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (q^(n-i)-1)

def gaussian (q n k : ℕ) : ℕ := reduced q n k / reduced q k k

def planeOrder (p m k : ℕ) : ℕ := gaussian (size p m) (6*m) k

end BoundaryDomains.Phase
