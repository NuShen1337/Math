import Paper.Foundations.GroupProgram.SmallResiduals
import Paper.Foundations.GroupProgram.FirstPrice
import Paper.Inverse.Limits.TraceNorm
import Paper.Inverse.Programs.RankModels
import Statement.Inverse.Transfer.UniversalData

/-! # The first three-table program has HS models but no rank models -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open RootTable

theorem first_hs : Nonempty (HSModel .complex firstProgram) := by
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose D hd T ht he using fun n => small_residuals 1 1 (hp n)
  refine ⟨⟨D,hd,T,ht,fun j => ?_⟩⟩
  have hv : Tendsto (fun n => (u n)^2) atTop (𝓝 0) := by simpa using hu.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => hs_nonneg _) (fun n => hs_op (hd n) (he n j).le)

theorem first_no_rank : ¬Nonempty (RankModel .complex firstProgram) := by
  rintro ⟨M⟩
  have h := M.zero_cost
  rw [first_best] at h
  norm_num at h

theorem models_fail : ¬ModelsTransfer := by
  intro h
  exact first_no_rank (h _ _ firstProgram first_hs)

end BoundaryDomains.RankRing
