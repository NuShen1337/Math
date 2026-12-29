import Theoretical.Inverse.FieldBalance.StrictRepair
import Statement.Inverse.Repair.PartitionData
import Theoretical.Inverse.LocalEstimates.SquareErrors
import Theoretical.Inverse.Division.Slot

/-! # Defect bounds for strict completions before and after repetition -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable [Fintype I] {T Q : Table I d}

theorem nested_repair (ht : ∀ i, IsProjection (T i)) (hq : Clique Q)
    (hu : (∑ i, Q i) = 1) (he : ∀ i, Q i * T i = T i) :
    Repaired 0 T Q := by
  have hv (i) := remove_rank (hq.proj i) (ht i) (he i)
  have hs : (∑ i, (Q i - T i).rank) + totalRank T = d := by
    rw [totalRank,← Finset.sum_add_distrib]
    simp only [hv]
    exact hq.full_iff.mpr hu
  refine ⟨hq,hu,fun a h i => ?_⟩
  have hl : (Q i - T i).rank ≤ ∑ j, (Q j - T j).rank :=
    Finset.single_le_sum (f := fun j => (Q j - T j).rank) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hn : Near a 1 (Q i) (T i) := h.insert ((hq.proj i).diff (ht i) (he i)) (by omega)
  exact hn.weak (by decide)

theorem lifted_completion (h : Fits F (fun i j : I => i ≠ j) 0 T)
    (hq : Clique Q) (hu : (∑ i, Q i) = 1) (he : ∀ i, Q i * T i = T i) (k : ℕ) :
    Repaired 0 (fun i => amplify k (T i)) (fun i => amplify k (Q i)) := by
  refine nested_repair (h.amplified k).proj (amplified_clique hq k) ?_ ?_
  · rw [← map_sum,hu,Program.amplified_identity]
  · intro i
    rw [← amplify_mul,he]

theorem strict_repair (h : Fits F (fun i j : I => i ≠ j) 0 T) (u : I) :
    ∃ Q : Table I d, Repaired 0 T Q ∧ ∀ i, Entries F (Q i) := by
  obtain ⟨Q,hq,hf,hu,he⟩ := close_field_clique h u
  exact ⟨Q,nested_repair h.proj hq hu he,hf⟩

end BoundaryDomains.Compiler
