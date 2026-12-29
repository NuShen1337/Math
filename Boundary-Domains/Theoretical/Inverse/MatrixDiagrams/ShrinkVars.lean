import Theoretical.Inverse.MatrixDiagrams.FiniteSupport
import Theoretical.Inverse.Division.DivisionEval

/-! # Restricting HS models to a finite alphabet -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem restrict_hs (L : J → Expr I) {s : Finset I} {p : I → ↥s}
    (hp : ∀ j, ∀ v ∈ symbols (L j), (p v).val = v)
    (hm : Nonempty (HSModel .complex L)) :
    Nonempty (HSModel .complex (fun j => Program.rename p (L j))) := by
  obtain ⟨M⟩ := hm
  refine ⟨⟨M.order,M.positive,fun n v => M.assign n v.val,fun n v => M.feasible _ _,fun j => ?_⟩⟩
  apply (M.limit j).congr
  intro n
  rw [eval_rename]
  exact congrArg hsSquare (local_eval _ _ _ (fun v hv => by simp [hp j v hv]))

end BoundaryDomains.RankRing
