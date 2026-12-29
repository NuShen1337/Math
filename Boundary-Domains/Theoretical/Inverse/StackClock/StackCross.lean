import Theoretical.Inverse.StackClock.StackColumns
import Theoretical.Inverse.Pullback.PullWord

/-! # Compression of the repeated layers by the two columns -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem stack_mixed (p : ℚ) (f : ℕ → Square d) (n : ℕ) :
    mixed (stack p d n).head (stack p d n).tail (levels f n) = 0 ∧
    mixed (stack p d n).tail (stack p d n).head (levels f n) = 0 := by
  cases n with
  | zero => simp only [levels,mixed,Matrix.mul_zero,Matrix.zero_mul,add_zero,and_self]
  | succ n => exact ⟨top_cross _ _ _ _,bottom_cross _ _ _ _⟩

theorem head_levels (p : ℚ) (f : ℕ → Square d) (n : ℕ) (h : n=0 → f 0=0) :
    pull (stack p d n).head (levels f n) = copies (f 0) n := by
  cases n with
  | zero => rw [h rfl]; exact pull_zero _
  | succ n => exact top_pull _ _ _ _

theorem tail_levels (p : ℚ) (f : ℕ → Square d) (n : ℕ) (h : f n=0) :
    pull (stack p d n).tail (levels f n) = levels (fun i => f (i+1)) n := by
  induction n generalizing f with
  | zero => exact pull_zero _
  | succ n ih =>
    let g := fun i => f (i+1)
    have hm := stack_mixed p g n
    have hg : n=0 → g 0=0 := fun he => by subst n; exact h
    rw [stack,levels,bottom_pull,levels,head_levels p g n hg,ih g h,hm.1,hm.2]
    rfl

theorem stack_commute (p : ℚ) (f : ℕ → Square d) (n : ℕ) :
    (stack p d n).H*levels f n = levels f n*(stack p d n).H := by
  induction n generalizing f with
  | zero => rw [levels,Matrix.zero_mul,Matrix.mul_zero]
  | succ n ih =>
    rw [stack,attach,levels]
    simp only [pair_times,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,ih]

end BoundaryDomains.Controller
