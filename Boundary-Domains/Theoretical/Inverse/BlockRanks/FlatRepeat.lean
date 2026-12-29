import Theoretical.Inverse.BlockRanks.FlatProduct
import Theoretical.Inverse.Forms.CommonGram

/-! # Reordering direct sums before taking rank -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem copies_reindex [Zero R] (k : ℕ) (A : Matrix I J R) (e : I ≃ K) (f : J ≃ L) :
    copies k (reindex e f A) =
      reindex (e.prodCongr (Equiv.refl (Fin k))) (f.prodCongr (Equiv.refl (Fin k))) (copies k A) := by
  ext i j
  simp [copies,blockDiagonal_apply,reindex_apply]

theorem copies_rank [Fintype I] [Fintype J] (k : ℕ) (A : Matrix I J ℂ) :
    (copies k A).rank = A.rank * k := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  have hv := Factor.repeat_rank k (reindex e f A)
  rw [Factor.repeatMap,rank_reindex,rank_reindex] at hv
  change (copies k (reindex e f A)).rank = _ at hv
  rw [copies_reindex,rank_reindex] at hv
  exact hv

theorem flat_copies_rank [Fintype I] [Fintype J] (k : ℕ) (A : Grid I J d) :
    (flat (copies k A)).rank = (flat A).rank*k := by
  let e (U : Type) : (U × Fin k) × Fin d ≃ (U × Fin d) × Fin k :=
    ⟨fun p => ((p.1.1,p.2),p.1.2),fun p => ((p.1.1,p.2),p.1.2),fun _ => rfl,fun _ => rfl⟩
  have he : flat (copies k A) = (copies k (flat A)).submatrix (e I) (e J) := by
    ext i j
    simp only [flat,Matrix.comp_apply,copies,blockDiagonal_apply,submatrix_apply,e,Equiv.coe_fn_mk]
    split <;> rfl
  rw [he,rank_submatrix,copies_rank]

end BoundaryDomains.RankRing
