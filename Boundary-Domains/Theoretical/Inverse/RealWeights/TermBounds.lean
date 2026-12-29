import Statement.Inverse.RealWeights.WeightedDigits

/-! # The exact separation between zero and one at a digit -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem chosen_bounds (hp : ∀ i, 0 < W i) (B : ℕ → Prop) (i : ℕ) :
    0 ≤ chosen W B i ∧ chosen W B i ≤ W i := by
  unfold chosen
  split_ifs <;> simp [(hp i).le]

theorem summable_chosen (hw : Summable W) (hp : ∀ i, 0 < W i) (B : ℕ → Prop) :
    Summable (chosen W B) := by
  exact Summable.of_nonneg_of_le (fun i => (chosen_bounds hp B i).1)
    (fun i => (chosen_bounds hp B i).2) hw

theorem after_bit (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3) (B : ℕ → Prop) (i : ℕ) :
    segment W B (i+1) ≤ ∑' j, chosen W B j ∧
    (∑' j, chosen W B j) < segment W B (i+1) + W i/3 := by
  let f := chosen W B
  have hf := summable_chosen hw hp B
  have he : segment W B (i+1) + ∑' j, f (j+(i+1)) = ∑' j, f j :=
    hf.sum_add_tsum_nat_add _
  have hl : 0 ≤ ∑' j, f (j+(i+1)) := tsum_nonneg fun _ => (chosen_bounds hp B _).1
  have hu : ∑' j, f (j+(i+1)) < W i/3 :=
    lt_of_le_of_lt (Summable.tsum_le_tsum (fun j => (chosen_bounds hp B _).2)
      ((summable_nat_add_iff _).mpr hf) ((summable_nat_add_iff _).mpr hw)) (ht i)
  rw [← show segment W B (i+1) + ∑' j, f (j+(i+1)) = ∑' j, chosen W B j from he]
  exact ⟨le_add_of_nonneg_right hl,add_lt_add_right hu _⟩

theorem bit_distance (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3) (B : ℕ → Prop) (i : ℕ) :
    let y := (∑' j, chosen W B j) - segment W B i
    (B i → W i ≤ y) ∧ (¬B i → y < W i/3) := by
  obtain ⟨hl,hu⟩ := after_bit hw hp ht B i
  rw [show segment W B (i+1) = segment W B i + chosen W B i from sum_range_succ _ _] at hl hu
  constructor
  · intro hb
    rw [chosen,ite_eq_left hb] at hl
    linarith
  intro hb
  rw [chosen,ite_eq_right hb] at hu
  linarith

end BoundaryDomains.Digit
