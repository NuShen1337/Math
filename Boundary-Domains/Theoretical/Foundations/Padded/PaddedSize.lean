import Statement.Foundations.Oracle.JumpData
import Statement.Foundations.Padded.PaddedModel
import Theoretical.Foundations.Corners.JoinTables
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Sizes and connectedness even with zero padding -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem padded_card [Fintype V] (X : SimpleGraph V) (m p : ℕ) :
    Fintype.card (((Fin 8 × V) ⊕ Fin (8*m-3)) ⊕ Fin p) = baseSize X m + p := by
  simp only [baseSize,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem padded_connected [Nonempty V] (X : SimpleGraph V) (hm : 0 < m) (p : ℕ) :
    (padded X m p).Connected := by
  let b : Fin (8*m-3) := ⟨0,by omega⟩
  let x : Fin 8 × V := (0,Classical.arbitrary V)
  have hx (i : Fin 8 × V) (j : Fin (8*m-3)) :
      (padded X m p).Reachable (.inl (.inl i)) (.inl (.inr j)) :=
    (join_left.mpr (join_cross i j)).reachable
  have reach (v) : (padded X m p).Reachable v (.inl (.inr b)) := by
    rcases v with (i|j)|k
    · exact hx i b
    · exact (hx x j).symm.trans (hx x b)
    · exact (join_cross (G := base X m) (H := (⊤ : SimpleGraph (Fin p))) (.inr b) k).reachable.symm
  exact SimpleGraph.Connected.mk (fun u v => (reach u).trans (reach v).symm)

variable [Fintype V] {e : ℕ}

theorem Constant.base_pos (c : Constant X m (Effective.Halt e)) : 0 < baseSize X m := by
  have := c.cap_pos
  unfold baseSize
  omega

theorem Constant.size_bound (c : Constant X m (Effective.Halt e)) :
    8 * Fintype.card V + 1 ≤ baseSize X m := by
  have := c.cap_pos
  unfold baseSize
  omega

theorem Constant.side_size (c : Constant X m (Effective.Halt e)) :
    (↑(8*m-3:ℕ):ℝ) = 8*(m:ℝ)-3 := by
  have hm := c.cap_pos
  rw [Nat.cast_sub (by omega)]
  norm_num

theorem Constant.cap_floor (c : Constant X m (Effective.Halt e)) : 1 ≤ capValue m (Effective.Halt e) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast c.cap_pos
  rw [capValue]
  split <;> linarith

theorem Constant.cap_side (c : Constant X m (Effective.Halt e)) : (↑(8*m-3:ℕ):ℝ) ≤ capValue m (Effective.Halt e) := by
  rw [c.side_size,capValue]
  split <;> linarith

end BoundaryDomains.Saturation
