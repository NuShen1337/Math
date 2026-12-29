import Statement.Inverse.ClockProgram.UnitForms

/-! # The substitution and constant rules -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

theorem value_subst (Y : V → R) (g : I → Expr V) (e : Expr I) :
    value Y (insertExpr g e) = value (fun i => value Y (g i)) e := by
  induction e with
  | var i => rfl
  | const q => rfl
  | add e f he hf => exact congrArg₂ (·+·) he hf
  | mul e f he hf => exact congrArg₂ (·*·) he hf
  | adj e he => exact congrArg star he

theorem value_one (Y : V → R) : value Y (.const 1) = 1 := by
  rw [value,ringValue,Rat.cast_one,map_one]

theorem value_zero (Y : V → R) : value Y (.const 0) = 0 := by
  rw [value,ringValue,Rat.cast_zero,map_zero]

theorem value_sub (Y : V → R) (e g : Expr V) :
    value Y (Program.difference e g) = value Y e - value Y g := by
  simp only [Program.difference,value,ringValue,Rat.cast_neg,Rat.cast_one,map_neg,map_one,
    neg_one_mul,sub_eq_add_neg]

theorem value_mid (Y : V → R) (e g : Expr V) :
    value Y (mid e g) = half (value Y e) (value Y g) := by
  rw [mid,value,ringValue,ringValue,half,Algebra.smul_def]
  rfl

theorem value_cross (Y : V → R) (e g : Expr V) :
    value Y (cross e g) = value Y e*value Y g - value Y g*value Y e := by
  rw [cross,value_sub]
  rfl

end BoundaryDomains.Controller
