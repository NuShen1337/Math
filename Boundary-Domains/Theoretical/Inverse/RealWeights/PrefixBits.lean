import Theoretical.Inverse.RealWeights.TermBounds

/-! # Masking a finite binary prefix and recovering the residual -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem encode (B : ℕ → Prop) (n : ℕ) :
    ∃ m : ℕ, ∀ i < n, m.testBit i ↔ B i := by
  induction n generalizing B with
  | zero => exact ⟨0,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih (fun i => B (i+1))
    refine ⟨Nat.bit (decide (B 0)) m,?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_bit_succ]
      exact hm i (Nat.lt_of_succ_lt_succ hi)

theorem residual_at {m i : ℕ} (h : ∀ j < i, m.testBit j ↔ B j) (x : ℝ) (W : ℕ → ℝ) :
    residue W x m i = x - segment W B i := by
  unfold residue segment
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [chosen,h j (mem_range.mp hj)]

end BoundaryDomains.Digit
