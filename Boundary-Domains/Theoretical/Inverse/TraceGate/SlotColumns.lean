import Statement.Inverse.TraceGate.TraceGateData
import Theoretical.Inverse.BlockRanks.FlatRepeat

/-! # Rank and entries of the diagonal replication -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem rank_repeated (P : Square d) (k : ℕ) :
    (flat (repeatSlot k P)).rank = k * P.rank := by
  let e := Equiv.prodComm (Fin k) (Fin d)
  have he : flat (repeatSlot k P) = (copies k P).submatrix e e := by
    ext ⟨i,s⟩ ⟨j,t⟩
    simp only [flat,Matrix.comp_apply,repeatSlot,diagonal_apply,submatrix_apply,
      copies,blockDiagonal_apply,e,Equiv.prodComm_apply,Prod.swap_prod_mk]
    split <;> rfl
  rw [he,rank_submatrix,copies_rank,Nat.mul_comm]

theorem flat_zone (k l d : ℕ) :
    flat (zone (Square d) k l) = diagonal fun i : Fin k × Fin d =>
      if i.1.val < l then (1:ℂ) else 0 := by
  ext ⟨i,j⟩ ⟨s,t⟩
  by_cases hi : i=s
  · subst s
    by_cases hj : j=t <;> by_cases h : i.val < l <;> simp [flat,zone,hj,h]
  · simp [flat,zone,hi]

end BoundaryDomains.RankRing
