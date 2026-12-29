import Theoretical.Inverse.Obstruction.RepeatProfile
import Paper.Inverse.MatrixSlots.SourceSlots
import Paper.Inverse.Limits.TraceNorm

/-! # From arbitrarily good graph tables to one list with HS models -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem pins_have_model [Fintype I] (G : I → I → Prop) (q : I → Fin (k+1))
    (hp : ∀ t : ℝ, 0 < t → ∃ d, 0 < d ∧ ∃ P : Table I d, Fits .complex G t P ∧
      ∀ v, (q v).val*d ≤ k*(P v).rank) :
    Nonempty (HSModel .complex (gateChecks G (fun v => (q v).val) k)) := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose D hd P hf hq using fun n => hp (u n) (hu n)
  apply gate_model G _ (fun v => Nat.le_of_lt_succ (q v).isLt)
    (w:=atTop) (Eventually.of_forall hd) P (fun n v => ⟨(hf n).proj v,hq n v⟩)
  intro a b hab
  have hv : Tendsto (fun n => u n ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => hs_nonneg _) (fun n => hs_op (hd n) ((hf n).edge a b hab))

end BoundaryDomains.RankRing
