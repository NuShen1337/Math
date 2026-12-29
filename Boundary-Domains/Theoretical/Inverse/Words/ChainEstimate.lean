import Theoretical.Inverse.Words.ChainWire

/-! # Telescoping in threshold rank -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem head_error (A B C M : Square d) (hm : ‖M‖ ≤ 1) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    badCount (A-M*C) (t+s) ≤ badCount (A-M*B) t + badCount (B-C) s := by
  have h := badCount_left hm (B-C) hs
  rw [one_mul] at h
  rw [← sub_add_sub_cancel A (M*B) (M*C),← Matrix.mul_sub]
  exact (badCount_add _ _ ht hs).trans (Nat.add_le_add_left h _)

theorem chain_charge (w : Wrd V) (hx : Feasible F X) (Y : Table (chain w).Aux d) (ht : 0 ≤ t) :
    badCount ((chain w).output X Y - wordValue X w) (w.length*t) ≤ (chain w).charge X Y t := by
  induction w with
  | nil =>
    rw [empty_output,wordValue,sub_self,List.length_nil,Nat.cast_zero,zero_mul,
      badCount_zero (by simp)]
    exact Nat.zero_le _
  | cons a w ih =>
    simp only [chain] at Y ⊢
    obtain ⟨A,Z,rfl⟩ := head_decompose (chain w) a Y
    rw [head_output,head_charge,wordValue,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_comm (w.length:ℝ),add_mul,one_mul]
    exact (head_error _ _ _ _ (atom_bound hx _) ht (by positivity)).trans
      (Nat.add_le_add_left (ih Z) _)

end BoundaryDomains.Short
