import Theoretical.Foundations.MagicSquare.MagicEigen

/-! # Conflicting assignments are orthogonal on a common cell -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem conflicting_cells {u v : Vertex} {i j : Fin 3}
    (h : cell u.1 i = cell v.1 j) (hn : signs u.1 u.2 i ≠ signs v.1 v.2 j) :
    table u * table v = 0 := by
  have hv := cell_sign v.1 v.2 j
  rw [← h] at hv
  exact conflicting (joint_projection _ _) (board_star _) (cell_sign _ _ i) hv hn

theorem distinct_answers {c : Context} {a b : Answer} (h : a ≠ b) :
    joint c a * joint c b = 0 := by
  by_cases he : a.1 = b.1
  · have hd : a.2 ≠ b.2 := fun e => h (Prod.ext he e)
    exact conflicting (joint_projection _ _) (observable_star c 1)
      (second_sign c a) (second_sign c b) hd
  · exact conflicting (joint_projection _ _) (observable_star c 0)
      (first_sign c a) (first_sign c b) he

theorem edge_zero {u v : Vertex} (h : graph.Adj u v) : table u * table v = 0 := by
  rcases h with ⟨hn,he|⟨i,j,he,hv⟩⟩
  · obtain ⟨c,a⟩ := u
    obtain ⟨d,b⟩ := v
    obtain rfl : c = d := he
    exact distinct_answers (fun hab => hn (Prod.ext rfl hab))
  · exact conflicting_cells he hv

end BoundaryDomains.Magic
