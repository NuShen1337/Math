import Theoretical.Inverse.RealWeights.PrefixBits

/-! # The two strict tests at two thirds of the current weight -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem next_iff (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3) {m i : ℕ}
    (ha : ∀ j < i, m.testBit j ↔ B j) :
    check W (∑' j, chosen W B j) m i ↔ (m.testBit i ↔ B i) := by
  obtain ⟨hl,hu⟩ := bit_distance hw hp ht B i
  rw [check,residual_at ha]
  have hi := hp i
  by_cases h : B i
  · have h₁ := hl h
    have ht : W i + W i < ((∑' j, chosen W B j) - segment W B i) +
        ((∑' j, chosen W B j) - segment W B i) +
        ((∑' j, chosen W B j) - segment W B i) := by linarith
    simp only [h,ht,not_lt_of_ge ht.le,and_true,and_false,or_false,iff_true]
  have h₁ := hu h
  have ht : ((∑' j, chosen W B j) - segment W B i) +
      ((∑' j, chosen W B j) - segment W B i) +
      ((∑' j, chosen W B j) - segment W B i) < W i + W i := by linarith
  simp only [h,ht,not_lt_of_ge ht.le,and_true,and_false,false_or,iff_false]

theorem check_prefix (hw : Summable W) (hp : ∀ i, 0 < W i)
    (ht : ∀ i, ∑' j, W (j+(i+1)) < W i/3) (B : ℕ → Prop) (m n : ℕ) :
    (∀ i < n, check W (∑' j, chosen W B j) m i) ↔
      ∀ i < n, m.testBit i ↔ B i := by
  constructor
  · intro he
    induction n with
    | zero => intro i hi;omega
    | succ n ih =>
      have hh := ih (fun i hi => he i (Nat.lt_succ_of_lt hi))
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hu|rfl
      · exact hh i hu
      exact (next_iff hw hp ht hh).mp (he _ hi)
  intro he i hi
  exact (next_iff hw hp ht (fun j hj => he j (lt_trans hj hi))).mpr (he i hi)

end BoundaryDomains.Digit
