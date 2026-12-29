import Theoretical.Inverse.MatrixDiagrams.ShrinkVars

/-! # The list transfer assertion also covers an infinite supply of names -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem extend_rank [Fintype J] (L : J → Expr I) (p : I → K)
    (hm : Nonempty (RankModel .complex (fun j => Program.rename p (L j)))) :
    Nonempty (RankModel .complex L) := by
  obtain ⟨M⟩ := hm
  refine ⟨⟨M.order,M.positive,fun n v => M.assign n (p v),fun n v => M.feasible _ _,?_⟩⟩
  apply M.limit.congr
  intro n
  simp only [rankCost,eval_rename,Function.comp_def]

theorem transfer_names [Nonempty I] [Fintype J] (h : ModelsTransfer)
    (L : J → Expr I) (hm : Nonempty (HSModel .complex L)) :
    Nonempty (RankModel .complex L) := by
  obtain ⟨s,p,hp⟩ := name_retraction L (Classical.arbitrary I)
  exact extend_rank L p (h _ _ _ (restrict_hs L hp hm))

end BoundaryDomains.RankRing
