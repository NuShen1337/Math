import Theoretical.Inverse.Counter.ControlProgress
import Theoretical.Inverse.Pullback.PullConstant

/-! # The integer size of the finite test list absorbs all one-step coefficients -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem allowance_one [Fintype I] (f : I → Expr V) : 1 ≤ allowance f :=
  Nat.le_add_right _ _

theorem allowance_bound [Fintype I] (f : I → Expr V) (i : I) : expense (f i)+2 ≤ allowance f :=
  (single_le_sum (f:=fun j => expense (f j)+2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (Nat.le_add_left _ _)

variable [Fintype Q] [Fintype K] [Fintype J] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {T : TableCode Q V J} {v : V} {Z' : ℕ → Panel Q K V → R}

theorem snapshot_error (h : Snapshot D (panel C T v) r Z') (hr : 0 ≤ r) (t : ℕ)
    (i : Tests Q K J) :
    D.rk (value (combine (Z' t) (Z' (t+1))) ((panel C T v).step i)) ≤
      sizeCode C T v*growth t*r := by
  refine (h.step t i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (growth_one t))) hr)
  exact_mod_cast allowance_bound (panel C T v).step i

theorem snapshot_state (h : Snapshot D (panel C T v) r Z') (hr : 0 ≤ r) (t : ℕ) :
    Accurate D (sizeCode C T v*growth t*r) (C.state t) (Z' t) := by
  have ht := zero_le_one.trans (growth_one t)
  induction t with
  | zero =>
    have ha : 1 ≤ (sizeCode C T v:ℝ) := by exact_mod_cast allowance_one (panel C T v).step
    intro i
    rw [growth,pow_zero,mul_one]
    exact (initial_accurate h i).weak (le_mul_of_one_le_left hr ha)
  | succ t ih =>
    have hg := zero_le_one.trans (growth_one t)
    rw [growth_step,show (sizeCode C T v:ℝ)*(8*growth t)*r=8*(sizeCode C T v*growth t*r) by ring]
    exact (ih hg).advance (by positivity) (snapshot_error h hr t)

end BoundaryDomains.Controller
