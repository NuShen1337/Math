import Statement.Bounds.TriangularGrid.EntryDigits

/-! # Counting all integer trials before checking their constraints -/

noncomputable section
namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


variable [Fintype V] [DecidableEq V]

theorem digits_card (V : Type) [Fintype V] [DecidableEq V] (d b : ℕ) :
    Fintype.card (Digits V d b) = (2*b+1)^((d+1).choose 2 * Fintype.card V) := by
  unfold Digits
  rw [Fintype.card_fun,Fintype.card_fun,Sym2.card,Fintype.card_fin,
    Fintype.card_fin,pow_mul]

theorem trial_size (V : Type) [Fintype V] [DecidableEq V] (D B : ℕ) :
    Fintype.card (Trial V D B) ≤
      D*B*(2*B+1)^(Fintype.card V * D * (D+1) / 2) := by
  have he : (D+1).choose 2 * Fintype.card V = Fintype.card V * D * (D+1) / 2 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,mul_comm (D+1),mul_comm _ (Fintype.card V),
      mul_assoc (Fintype.card V) D,Nat.mul_div_assoc _ (even_iff_two_dvd.mp (Nat.even_mul_succ_self D))]
  rw [← he]
  let t := (2*B+1)^((D+1).choose 2 * Fintype.card V)
  calc
    _ = ∑ i : Fin D, ∑ j : Fin B,
      (2*(j.val+1)+1)^((i.val+1+1).choose 2 * Fintype.card V) := by
        simp only [Trial,Fintype.card_sigma,digits_card]
    _ ≤ ∑ _i : Fin D, ∑ _j : Fin B, t := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply (Nat.pow_le_pow_left (by omega : 2*(j.val+1)+1 ≤ 2*B+1) _).trans
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.mul_le_mul_right _ (Nat.choose_mono 2 (by omega : i.val+1+1 ≤ D+1))
    _ = _ := by simp [t,mul_assoc]

end BoundaryDomains.Bounds.TriangleGrid
