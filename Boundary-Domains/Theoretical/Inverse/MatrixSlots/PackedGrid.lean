import Statement.Inverse.MatrixSlots.PackingSlot
import Theoretical.Inverse.BlockRanks.FlatProduct

/-! # Products, adjoints and ranks after changing the index set -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem pack_def (A : SlotBox k d) :
    packGrid k d A = reindex finProdFinEquiv finProdFinEquiv (flat A) := by
  rfl

theorem pack_rank (A : SlotBox k d) :
    (packGrid k d A).rank = (flat A).rank := by
  rw [pack_def,rank_reindex]

theorem pack_mul (A B : SlotBox k d) :
    packGrid k d (A*B) = packGrid k d A * packGrid k d B := by
  rw [pack_def,pack_def,pack_def,flat_mul]
  exact (submatrix_mul_equiv (flat A) (flat B) finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm).symm

theorem pack_star (A : SlotBox k d) :
    packGrid k d Aᴴ = (packGrid k d A)ᴴ := by
  rfl

theorem pack_proj {A : SlotBox k d} (ha : Aᴴ=A) (hb : A*A=A) :
    IsProjection (packGrid k d A) := by
  exact ⟨by rw [← pack_star,ha],by rw [← pack_mul,hb]⟩

end BoundaryDomains.RankRing
