import Theoretical.Bounds.WorstCase.TestCost
import Theoretical.Bounds.PortTests.ColumnRows
import Theoretical.Bounds.PortTests.PortLift

/-! # Operator control implies the tested entry bounds -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem split_fits (hl : lifts G H) (hx : ∀ u, (x u)ᴴ * x u = 1)
    {y : V → Block ℝ m r} (hy : GramFits (r := fun _ => r) G x y e) :
    Gram (fun u v => v ∈ H.adj u) (targetGram (splitFrame x)) (tolerance H e) (splitFrame y) := by
  refine ⟨unit_columns hy.1,fun u v hv => ?_⟩
  rw [frame_entry,splitFrame,splitFrame,column_inner]
  rcases ((test_iff hl).mp hv).2 with h|⟨ha,_⟩
  · have hf := (is_hard hl).mpr (Or.inl h.symm)
    rw [tolerance,ite_eq_left hf,h,hy.1,hx,sub_self,abs_zero]
  · obtain ⟨hf,he⟩ := hy.2 u.1 v.1 ha
    unfold tolerance
    split
    · next h =>
      have hh := ((is_hard hl).mp h).resolve_left (adj_ne ha)
      change |cross (r := fun _ => r) y (u.1,v.1) u.2 v.2 -
        cross (r := fun _ => r) x (u.1,v.1) u.2 v.2| ≤ 0
      rw [hf hh,sub_self,abs_zero]
    · exact (Real.norm_eq_abs _).symm.le.trans ((entry_le _ u.2 v.2).trans he)

theorem frame_to_scalar (hl : lifts G H) (hx : ∀ u, (x u)ᴴ * x u = 1)
    (he : 0 ≤ e) :
    gramCost (r := fun _ => r) G x e ∈ innerOrders H (targetGram (splitFrame x)) (tolerance H e) := by
  obtain ⟨Y,hY⟩ := gram_attained (r := fun _ => r) G hx he
  exact ⟨splitFrame Y,split_fits hl hx hY⟩

end BoundaryDomains.Bounds.Port
