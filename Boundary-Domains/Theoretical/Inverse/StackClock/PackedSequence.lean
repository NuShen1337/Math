import Theoretical.Inverse.StackClock.PairFacts
import Theoretical.Inverse.ClockProgram.ClockMetric

/-! # Repeated blocks, their dimension and the value of a fixed formula -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem size_eq (d n : ℕ) : size d n = 2^n*d := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    change size d n + size d n = _
    rw [ih,pow_succ',Nat.mul_assoc,two_mul]

theorem size_pos (hd : 0 < d) (n : ℕ) : 0 < size d n := by rw [size_eq]; positivity

theorem copies_box (h : InBox F X) (n : ℕ) : InBox F (copies X n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.pair ih

theorem copies_small (h : ‖X‖ ≤ s) (n : ℕ) : ‖copies X n‖ ≤ s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (NonUnitalStarAlgHom.norm_apply_le diagonalPair _).trans (max_le ih ih)

theorem copies_eval (f : Table V d) (e : Expr V) (n : ℕ) :
    value (fun i => copies (f i) n) e = copies (value f e) n := by
  simp only [matrix_value]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copies,pair_eval,ih]

theorem copies_count (X : Square d) (hs : 0 ≤ s) (n : ℕ) :
    badCount (copies X n) s=2^n*badCount X s := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    rw [copies,pair_count _ _ hs,ih,pow_succ',Nat.mul_assoc,two_mul]

theorem levels_box {f : ℕ → Square d} (h : ∀ i < n, InBox F (f i)) :
    InBox F (levels f n) := by
  induction n generalizing f with
  | zero => exact .zero _
  | succ n ih =>
    exact (copies_box (h 0 (by omega)) n).pair (ih (f:=fun i => f (i+1)) (fun i hi => h _ (by omega)))

end BoundaryDomains.Controller
