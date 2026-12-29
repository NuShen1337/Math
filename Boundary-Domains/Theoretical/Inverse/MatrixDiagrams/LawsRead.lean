import Theoretical.Inverse.MatrixDiagrams.TraceVariables

/-! # The errors in the ring diagram are precisely the coordinate relation errors -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem coordinate_law [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
    (M : MatrixEmbedding τ) (b : R → ℕ) (T : ∀ i, Table (R × Bool) (M.dim i))
    (ht : ∀ i r, eval (T i) (nameValue b r) = M.value r i) (j : Laws R) :
    negligible M.w (D:=M.dim) (fun i => eval (T i) (relations b j)) := by
  rcases j with (_|⟨r,s⟩|⟨r,s⟩|r)
  · simpa only [map_one,one_smul,relations,difference_eval,ht,eval,Rat.cast_one] using M.scalar 1
  · simpa only [relations,difference_eval,ht,eval] using M.add r s
  · simpa only [relations,difference_eval,ht,eval] using M.mul r s
  · simpa only [relations,difference_eval,ht,eval] using M.adj r

end BoundaryDomains.RankRing
