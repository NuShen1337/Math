import Theoretical.Inverse.EdgePhases.OffsetStep

/-! # The complete signed test list at a prescribed edge tolerance -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

open Forms LocalRepair

variable {d n a b : ℕ} {T U V : RootTable.Table d} {Z : Square d} {β : ℝ} {w : Text}

theorem shifted_tests (a b : ℕ) (hw : w.length = n+2)
    (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (h0 : errorSum T U V = 0) (hu : ∀ g, (T g).val ∈ unitary (Square d) ∧
      (U g).val ∈ unitary (Square d) ∧ (V g).val ∈ unitary (Square d))
    (he : Z = rotation β • tailValue T U V w 0) {z : ℝ} (hz : 0 ≤ z)
    (hb : |β| / (n+1 : ℝ) ≤ Real.sqrt 8 * z)
    (hq : ‖quartic Z‖ ≤ Real.sqrt 30 * z) (j : Test a b n) :
    ‖eval (shifted b n w T U V Z β) (tests a b n w j)‖ ≤ Real.sqrt (edgeWidth j) * z := by
  rcases j with ⟨_,i,g,l⟩ | ⟨i,k⟩ | k | ⟨⟩
  · rw [tests,shifted_group h hT hU hV h0,norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hz
  · rw [tests]
    change _ ≤ Real.sqrt ((8 : ℕ) : ℝ) * z
    rw [Nat.cast_ofNat]
    exact (shifted_word_bound hw (shifted_letter h hT hU hV hu) hu he i k).trans hb
  · rw [tests,shifted_next,norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hz
  · rw [tests,shifted_five,edgeWidth,Nat.cast_ofNat]
    exact hq

end BoundaryDomains.Phase
