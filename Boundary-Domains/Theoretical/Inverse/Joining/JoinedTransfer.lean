import Theoretical.Inverse.Joining.JoinedScore
import Theoretical.Inverse.Threads.ThreadScore

/-! # Completing all missing degrees preserves the physical order -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem ports_transfer [Fintype V] (G : SimpleGraph V) (M : Pairs n)
    (hn : 0 < n) (hj : 0 < Cycle.jump n) :
    WindowTransfer G (joinPorts G (withPairs M) (port n))
      ((Fintype.card (Socket G)*n:ℕ):ℝ) 1 (Cycle.jump n/2) := by
  refine ⟨one_pos,half_pos hj,?_,?_⟩
  · rintro F d z a hz _ ⟨hd,L,hf,hs⟩
    refine ⟨hd,_,fill_ports M hf hz,?_⟩
    rw [rank_to_score hd (ports_rank G L n)]
    exact add_le_add hs le_rfl
  rintro F d z a _ hw ⟨hd,L,hf,hs⟩
  rw [one_mul]
  have hr := ports_bound hn hf (hw.trans_lt (half_lt_self hj))
  exact ⟨hd,_,at_base hf,le_of_add_le_add_right (hs.trans (score_le_of_rank hd hr))⟩

end BoundaryDomains.Cubic
