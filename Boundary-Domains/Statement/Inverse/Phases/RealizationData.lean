import Statement.Inverse.Grassmann.PlaneData
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Unitary representations with a common scalar value of the table word -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

def Realizes (p d : ℕ) (ξ : unitary ℂ) : Prop :=
  0 < d ∧ ∃ T : Fin 3 → LocalTable p →* (Square d)ˣ,
    (∀ i x, T i (right p x) = T (i+1) (left p x)) ∧
    (∀ i x, (T i x).val ∈ unitary (Square d)) ∧
    (readWord (fun i x => T i (left p x)) (mainWord p)).val = ξ.val • (1 : Square d)

def available (p m d : ℕ) : Prop := ∀ ξ : unitary ℂ, ξ^m = 1 → Realizes p d ξ

end BoundaryDomains.Phase
