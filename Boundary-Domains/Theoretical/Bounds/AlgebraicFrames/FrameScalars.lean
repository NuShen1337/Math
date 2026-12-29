import Theoretical.Bounds.AlgebraicFrames.FrameSamples
import Statement.Bounds.Geometry.Definitions

/-! # Eventual order and arithmetic, including the exact radial floor -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {m d : ℕ} {r : V → ℕ}

theorem plus (x y : ℝ) : ∀ᶠ n in atTop, atIndex n (x+y) = atIndex n x + atIndex n y :=
  agrees (u := seq x + seq y) (ringOfPairs.add_mem (seq_mem x) (seq_mem y))

theorem times (x y : ℝ) : ∀ᶠ n in atTop, atIndex n (x*y) = atIndex n x * atIndex n y :=
  agrees (u := seq x * seq y) (ringOfPairs.mul_mem (seq_mem x) (seq_mem y))

theorem minus (x : ℝ) : ∀ᶠ n in atTop, atIndex n (-x) = -atIndex n x :=
  agrees (u := -seq x) (ringOfPairs.neg_mem (seq_mem x))

theorem subtract (x y : ℝ) : ∀ᶠ n in atTop, atIndex n (x-y) = atIndex n x - atIndex n y :=
  agrees (u := seq x - seq y) (ringOfPairs.sub_mem (seq_mem x) (seq_mem y))

theorem order {x y : ℝ} (h : x ≤ y) :
    ∀ᶠ n in atTop, atIndex n x ≤ atIndex n y := by
  rcases h.eq_or_lt with rfl|ht
  · exact Eventually.of_forall fun _ => le_rfl
  exact (tendsto_order.1 ((converges y).sub (converges x))).1 0 (sub_pos.mpr ht) |>.mono fun _ hn => (sub_pos.mp hn).le

theorem floor_algebraic (m a b : ℕ) : IsAlgebraic ℚ (radialFloor m a b) := by
  apply mem_algebraicClosure_iff.mp
  unfold radialFloor
  rcases max_choice (0:ℝ) (1 - max (a:ℝ) b / ((m:ℝ) - min (a:ℝ) b)) with h|h
  · rw [h]; exact zero_mem _
  rw [h]
  refine sub_mem (one_mem _) (div_mem ?_ (sub_mem (natCast_mem _ _) ?_))
  · rcases max_choice (a:ℝ) (b:ℝ) with e|e <;> rw [e] <;> exact natCast_mem _ _
  · rcases min_choice (a:ℝ) (b:ℝ) with e|e <;> rw [e] <;> exact natCast_mem _ _

end BoundaryDomains.Bounds.AlgFrame
