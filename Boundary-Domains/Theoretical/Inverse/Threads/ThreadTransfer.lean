import Theoretical.Inverse.Threads.ThreadReturn
import Theoretical.Inverse.Threads.ThreadScore

/-! # An integral shift and a linear loss for the subdivision -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem thread_transfer [Fintype V] (G : SimpleGraph V) (slot : V → Fin (n+1)) :
    WindowTransfer G (thread G slot) ((Fintype.card V*n:ℕ):ℝ) (penalty n) (width n) := by
  refine ⟨penalty_pos _,width_pos _,?_,?_⟩
  · rintro F d z a hz _ ⟨hd,L,hf,hs⟩
    refine ⟨hd,_,thread_extend slot hf hz,?_⟩
    rw [rank_to_score hd (thread_rank hf.proj n)]
    exact add_le_add hs le_rfl
  rintro F d z a hz hw ⟨hd,L,hf,hs⟩
  obtain ⟨M,hm,hr⟩ := thread_return hf hz hw
  exact ⟨hd,M,hm,le_of_add_le_add_right (hs.trans (score_le_of_rank hd hr))⟩

end BoundaryDomains.Cubic
