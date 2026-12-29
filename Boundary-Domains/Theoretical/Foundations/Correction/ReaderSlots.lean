import Theoretical.Foundations.Correction.GeneralCap
import Theoretical.Foundations.Correction.ExposedEdge

/-! # An exact loss account on all six cliques without divisibility assumptions -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

variable {T : Table Vertex d} {P : Table (Site k) d}

theorem slot_fits (h : Fits F edge z T) (p : Prompt) :
    Fits F (fun i j => i ≠ j) z (T ∘ block p) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,fun i j hn => h.edge _ _ (.inl ⟨p,i,j,hn,rfl,rfl⟩)⟩

theorem slot_bound (h : Fits F edge z T) (hz : 0 ≤ z) (ht : 25670*z < 1) (p : Prompt) :
    totalRank (T ∘ block p) ≤ d := by
  apply general_cap hz _ (slot_fits h p)
  simp [Slot,Answer]
  linarith

theorem arm_account (h : Fits F edge z T) (hz : 0 ≤ z) (ht : 25670*z < 1) :
    (∑ p, totalRank (T ∘ block p)) + readLoss T = Fintype.card Prompt * d := by
  unfold readLoss
  rw [← sum_add_distrib]
  simp [Nat.add_sub_of_le (slot_bound h hz ht _)]

theorem loss_account (hp : Fits F tests z P) (hz : 0 ≤ z) (ht : 25670*z < 1) :
    (∑ j, ∑ p, totalRank (P ∘ atPair j ∘ block p)) + lost P = k * (Fintype.card Prompt * d) := by
  unfold lost
  rw [← sum_add_distrib]
  have h (j) := arm_account (arm_fits hp j) hz ht
  simp only [readLoss,Function.comp_assoc] at h
  simp [h]

theorem loss_le (P : Table (Site k) d) (j : Fin k) (p : Prompt) :
    d - totalRank ((P ∘ atPair j) ∘ block p) ≤ lost P := by
  apply le_trans (single_le_sum (s := univ)
    (f := fun q => d - totalRank (P ∘ atPair j ∘ block q))
    (fun _ _ => Nat.zero_le _) (mem_univ p))
  exact single_le_sum (f := fun i : Fin k => ∑ q, (d - totalRank (P ∘ atPair i ∘ block q)))
    (fun _ _ => Nat.zero_le _) (mem_univ j)

end BoundaryDomains.Correction
