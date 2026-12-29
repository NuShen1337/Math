import Paper.Inverse.Continuity.SharpEndpoints
import Statement.Inverse.Transfer.UniversalData
import Paper.Inverse.Programs.RankModels
import Theoretical.Inverse.Programs.HSModel

/-! # How equality for simple graphs transfers rational lists -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem graph_transfer (h : EqualEndpoints) : ModelsTransfer := by
  intro V J _ _ L hm
  obtain ⟨p,H,_,_,_,he⟩ := Compiler.compiled_endpoints L
  have hz := (limiting_iff_model _ _).mpr hm
  rw [h _ H,sub_self,hz,sub_zero] at he
  exact (strict_iff_rank _ _).mp he.symm

end BoundaryDomains.RankRing
