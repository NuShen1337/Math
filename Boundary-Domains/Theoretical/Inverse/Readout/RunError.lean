import Theoretical.Inverse.Paths.FinalSigns
import Theoretical.Inverse.LocalEstimates.LocalPolar

/-! # Accumulating an error only along the letters of a single word -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge Program

variable {a : Allowance} {X : Table V m} {B : Axis → Square m}

theorem Row.accumulate (p : Row V) (hx : Feasible F X)
    (he : ∀ x : Step p, Near a k (B (p.axis x)) (bare X (p.letter x) * B (p.before x)))
    (n : ℕ) (x : Step p) (hn : (p.word x.1).length ≤ x.2.val + n) :
    Near a (n*k) (B (p.axis x)) (p.trail X (p.axis x) * B 0) := by
  induction n generalizing x with
  | zero => exact (Nat.not_le.mpr x.2.isLt (by simpa using hn)).elim
  | succ n ih =>
    have hp : Near a (n*k) (B (p.before x)) (p.trail X (p.before x) * B 0) := by
      rw [before,prev]
      split
      · rename_i h
        exact ih ⟨x.1,⟨x.2.val+1,h⟩⟩ (by dsimp; omega)
      · rw [rooted,p.trail_zero,Matrix.one_mul]
        exact Near.refl _ _ _
    have hu : ‖bare X (p.letter x)‖ ≤ 1 := unitary_bound ⟨_,bare_unitary hx _⟩
    rw [p.trail_step,Matrix.mul_assoc,Nat.succ_mul,add_comm]
    exact (he x).trans (hp.left hu)

theorem Row.run_error (p : Row V) (hx : Feasible F X)
    (he : ∀ x : Step p, Near a k (B (p.axis x)) (bare X (p.letter x) * B (p.before x)))
    (i : Axis) (hi : i ∈ p.path) :
    Near a (8*k) (B i) (p.trail X i * B 0) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  cases x with
  | none => rw [rooted,p.trail_zero,Matrix.one_mul]; exact Near.refl _ _ _
  | some x =>
    have hh : (p.word x.1).length ≤ 8 :=
      (Finset.single_le_sum (f := fun i => (p.word i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans p.budget
    exact p.accumulate hx he 8 x (by omega)

end BoundaryDomains.Compiler
