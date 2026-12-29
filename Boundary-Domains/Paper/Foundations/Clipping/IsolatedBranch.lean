import Theoretical.Foundations.Clipping.IndependentValues
import Theoretical.Foundations.Clipping.Multiplicity
import Theoretical.Foundations.Clipping.UnionWindows
import Paper.Foundations.Packing.JoinSoft
import Paper.Foundations.GroupGraphs.JoinSize
import Paper.Foundations.Packing.JoinBounds
import Paper.Foundations.GroupGraphs.UnitExample

/-! # A connected graph with a known strict score in every positive order -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

variable [Fintype V] [Fintype W]

theorem clipped_soft (h : unitValues G B) (H : SimpleGraph W) (k m : ℕ) :
    soft .complex (clipped H G k m).Adj = max (soft .complex H.Adj + k*B) (m:ℝ) := by
  unfold clipped
  rw [soft_join,soft_add,soft_repeat,h.2.2.2,(isolated_endpoints m _).2]

theorem independent_branch (h : unitValues G B) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hb : strict .complex H.Adj + k*((B:ℝ)-1) ≤ m) :
    (clipped H G k m).Connected ∧ plateau (clipped H G k m) m ∧
      gap (clipped H G k m) = max 0 (soft .complex H.Adj + (k:ℝ)*B - m) := by
  have hv := h.2.1
  have hne : Nonempty (W ⊕ (Fin k × V)) :=
    hv.elim fun x => ⟨.inr (⟨0,hk⟩,x)⟩
  have hs : strict .complex (H ⊕g repeatGraph G k).Adj ≤ m := by
    rw [strict_add,strict_repeat,h.2.2.1]
    exact hb
  have hp : plateau (clipped H G k m) m := fun F _ hd => join_constant F hd hs
  refine ⟨RootTable.connected_join _ hm,hp,?_⟩
  rw [gap,clipped_soft h,plateau_value hp,← max_sub_sub_right]
  simp [max_comm]

theorem clipped_plateau (h : unitValues G B) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : Fintype.card W + k*(B-1) ≤ m) (H : SimpleGraph W) :
    (clipped H G k m).Connected ∧ plateau (clipped H G k m) m ∧
      gap (clipped H G k m) = max 0 (soft .complex H.Adj + (k:ℝ)*B - m) := by
  apply independent_branch h hk hm
  apply le_trans (add_le_add_left (strict_size .complex H) _)
  have hc := Nat.cast_le (α := ℝ) |>.mpr hs
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h.1,Nat.cast_one] at hc
  exact hc

theorem unit_available : ∃ (B : ℕ) (U : Type) (_ : Fintype U) (G : SimpleGraph U),
    unitValues G B := by
  obtain ⟨B,U,hU,G,hb,_,hc,h⟩ := RootTable.unit_example
  have hn : 0 < Fintype.card U := by omega
  exact ⟨B,U,hU,G,by omega,Fintype.card_pos_iff.mp hn,(h .complex).2.2.1,(h .complex).2.2.2.1⟩

end BoundaryDomains.Clip
