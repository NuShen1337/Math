import Statement.Foundations.Clipping.UnionData
import Theoretical.Foundations.Tables.Endpoints
import Theoretical.Foundations.Tables.Edge

/-! # Exact dimensions for the independent branch -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

theorem isolated_value (m : ℕ) (F : Coeff) (hz : 0 ≤ z) :
    envelope F (isolated m).Adj z = m := by
  apply le_antisymm
  · apply envelope_le hz
    intro d _ P _
    simpa using score_le P
  · let P : Table (Fin m) 1 := fun _ => 1
    have hf : Fits F (isolated m).Adj z P :=
      ⟨fun _ => projection_one _,fun _ => admits_one_matrix F,fun _ _ h => (False.elim h)⟩
    simpa [P,score,totalRank,Matrix.rank_one] using hf.le_envelope Nat.one_pos

theorem isolated_endpoints (m : ℕ) (F : Coeff) :
    strict F (isolated m).Adj = m ∧ soft F (isolated m).Adj = m := by
  have hs : strict F (isolated m).Adj = m := isolated_value m F le_rfl
  exact ⟨hs,le_antisymm ((soft_le_envelope _ _ zero_lt_one).trans_eq
    (isolated_value m F zero_le_one)) (hs.ge.trans (strict_le_soft _ _))⟩

variable [Fintype V]

theorem strict_size (F : Coeff) (G : SimpleGraph V) : strict F G.Adj ≤ Fintype.card V :=
  envelope_le le_rfl (fun _ _ P _ => score_le P)

theorem plateau_value (h : plateau G m) (F : Coeff) : strict F G.Adj = m := by
  apply le_antisymm
  · exact envelope_le le_rfl fun d hd _ hp => hp.le_optimum.trans_eq (h F d hd)
  · obtain ⟨P,hp,he⟩ := optimum_attained F G.Adj 1 (le_refl (0:ℝ))
    exact ((h F 1 Nat.one_pos).symm.trans he.symm).trans_le (hp.le_envelope Nat.one_pos)

end BoundaryDomains.Clip
