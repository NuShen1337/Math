import Theoretical.Inverse.SharedScore.GlobalCount

/-! # The main control mark alone guarantees room for the independent join -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

open Compiler

theorem main_quota_ge_three {V J : Type} [Fintype J] [Fintype V]
    (R : J → Row V) : 3 ≤ globalQuota R := by
  have hm : 0 < Fintype.card (Compiler.Label R) :=
    Fintype.card_pos_iff.mpr ⟨.inl none⟩
  rw [globalQuota,primaryWeight]
  apply le_trans _ (Nat.le_add_right _ _)
  have hw : 1 ≤ (1 + Fintype.card J) * Fintype.card (Compiler.Label R) :=
    Nat.mul_pos (Nat.add_pos_left one_pos _) hm
  rw [Nat.mul_assoc]
  exact (show 3 ≤ 2^100*1 by decide).trans (Nat.mul_le_mul_left _ hw)

end BoundaryDomains.RootTable
