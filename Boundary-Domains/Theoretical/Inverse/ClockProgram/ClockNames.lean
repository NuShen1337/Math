import Statement.Inverse.ClockProgram.RegisterFacts
import Theoretical.Inverse.ClockProgram.GateEvaluation

/-! # All six families of tests evaluated on the register tuple -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

theorem wire_first (M : Local V I J) (p : ℚ) (f : Code V → R) (i : I) :
    value f (wiring M p (.inl i)) = value (trajectory f 0) (M.first i) := by
  rw [wiring,value_subst]
  rfl

theorem wire_step (M : Local V I J) (p : ℚ) (f : Code V → R) (j : J) :
    value f (wiring M p (.inr (.inl j))) = value (Paired f) (M.step j) := by
  rw [wiring,value_subst]
  simp only [value_branch,Paired]

theorem wire_cross (M : Local V I J) (p : ℚ) (f : Code V → R) (i : Bool × V) :
    value f (wiring M p (.inr (.inr (.inl i)))) = (split f).H*Paired f i - Paired f i*(split f).H := by
  rw [wiring,value_cross,value_pointer,value_branch]
  rfl

theorem wire_iso (M : Local V I J) (p : ℚ) (f : Code V → R) (q : Bool) :
    value f (wiring M p (.inr (.inr (.inr (.inl q))))) =
      pull (fun i => f (column q i)) 1 - 1 := by
  rw [wiring,value_sub,value_lift,value_one]

theorem wire_row (M : Local V I J) (p : ℚ) (f : Code V → R) (i j : Bool) :
    value f (wiring M p (.inr (.inr (.inr (.inr (.inl (i,j))))))) =
      (split f).head i *star ((split f).head j) +
      (split f).tail i *star ((split f).tail j) - slot R i j := by
  rw [wiring,value_sub]
  by_cases h : i=j
  · simp only [slot,h,↓reduceIte,value_one]
    rfl
  · simp only [slot,h,↓reduceIte,value_zero]
    rfl

theorem wire_clock (M : Local V I J) (p : ℚ) (f : Code V → R) (q i : Bool) :
    value f (wiring M p (.inr (.inr (.inr (.inr (.inr (q,i))))))) =
      (split f).H*f (column q i) -
      if q then (p:ℂ) • (f (column q i)*(split f).H) else f (column q i) := by
  have hp := value_pointer f
  rw [value] at hp
  cases q <;> rw [wiring,value_sub] <;>
    simp only [↓reduceIte,Bool.false_eq_true,value,ringValue,hp,Algebra.smul_def]

end BoundaryDomains.Controller
