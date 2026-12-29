import Theoretical.Inverse.ClockProgram.FormEvaluation
import Statement.Inverse.ClockProgram.WireData
import Statement.Inverse.Discount.PriceData

/-! # Identifying the variables and tests in any star algebra -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

theorem value_pair (Y : Bool × V → R) (e : Expr V) :
    value Y (insertExpr twins e) = value (joinPair Y) e := by
  rw [value_subst]
  have h : (fun i => value Y (twins i)) = joinPair Y := by
    funext i
    rw [twins,value_mid]
    rfl
  rw [h]

theorem value_pointer (f : Code V → R) :
    value f pointer = (split f).H := by
  rw [pointer,value_mid]
  rfl

theorem value_lift (f : Code V → R) (q : Bool) (e : Expr (Code V)) :
    value f (liftCol q e) = pull (fun i => f (column q i)) (value f e) := by rfl

theorem value_branch (f : Code V → R) (v : Bool × V) :
    value f (branch v) =
      combine (fun i => f (letter i)) (fun i => pull (split f).tail (f (letter i))) v := by
  rcases v with ⟨_|_,v⟩ <;> rfl

theorem value_payment (f : Code V → R) (M : Local V I J) :
    value f (payment M) = bill (split f).H (f (letter M.pay)) (f coin) (f (token false)) (f (token true)) := by
  unfold payment
  dsimp only
  rw [value_sub,value_sub,value_cross]
  simp only [bill,Controller.missing,value,ringValue]
  have h := value_pointer f
  rw [value] at h
  rw [h]
  have e := value_sub f (.const 1) (.var (letter M.pay))
  rw [value_one] at e
  simp only [value,ringValue] at e
  rw [e]

end BoundaryDomains.Controller
