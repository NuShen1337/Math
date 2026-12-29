import Theoretical.Inverse.Joining.HubConnect
import Theoretical.Inverse.Threads.ThreadScore

/-! # One edge pays exactly one unit for connecting the graph -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem fan_transfer [Fintype V] (G : SimpleGraph V) :
    WindowTransfer G (fan G) (↑(1:ℕ)) 1 (1/2) := by
  refine ⟨one_pos,by norm_num,?_,?_⟩
  · rintro F d z a hz _ ⟨hd,L,hf,hs⟩
    refine ⟨hd,_,fan_assignment hf hz,?_⟩
    have hr : totalRank (Sum.elim L (fun b : Bool => if b then 1 else 0)) =
        totalRank L + 1*d := by simp [totalRank,Fintype.sum_sum_type]
    rw [rank_to_score hd hr]
    exact add_le_add hs le_rfl
  rintro F d z a _ hw ⟨hd,L,hf,hs⟩
  rw [one_mul]
  refine ⟨hd,_,fan_restrict hf,le_of_add_le_add_right (hs.trans (score_le_of_rank hd ?_))⟩
  have h := hf.edge_rank (u:=.inr true) (v:=.inr false) (by simp [fan]) (by linarith)
  simp only [totalRank,Fintype.sum_sum_type,Fintype.sum_bool,one_mul]
  exact Nat.add_le_add_left h _

end BoundaryDomains.Cubic
