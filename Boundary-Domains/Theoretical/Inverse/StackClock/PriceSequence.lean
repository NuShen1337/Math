import Theoretical.Inverse.StackClock.PlateAdjoin
import Theoretical.Inverse.StackClock.PackedSequence
import Theoretical.Inverse.StackClock.StackCross
import Theoretical.Inverse.LayerPrice.ChargeScalar
import Theoretical.Inverse.Orders.RationalMix
import Statement.Inverse.Discount.DiscountData

/-! # The trace of a complete finite run -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem copies_trace (X : Square d) (n : ℕ) :
    (copies X n).trace = 2^n*X.trace := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih => rw [copies,Plateau.pair_trace,ih,pow_succ']; ring

theorem missing_scalar (X : Square d) (h : IsProjection X) :
    missing 1 (copies X n) = 1-copies X n := by
  have hh : IsProjection (copies X n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact diagonalPair_proj ih ih
  simpa only [Rat.cast_one,one_smul,one_pow] using layer_form (q:=1) hh

theorem missing_discount (p : ℚ) (A X : Square d) :
    missing ((p:ℂ) • A) X = ((p:ℂ)^2) • missing A X := by
  simp only [missing,Matrix.smul_mul,star_smul,star_ratCast,Matrix.mul_smul,smul_smul,pow_two]

theorem first_deficit {X : Square d} (h : IsProjection X) (n : ℕ) :
    (missing 1 (copies X n)).trace.re = (2:ℝ)^n * ((d:ℝ)-X.rank) := by
  rw [missing_scalar X h,trace_sub,copies_trace,h.trace_eq_rank,trace_one,Fintype.card_fin,size_eq]
  have e : ((2:ℂ)^n).re=(2:ℝ)^n := by
    rw [show (2:ℂ)^n=(((2:ℝ)^n:ℝ):ℂ) by push_cast; exact rfl,Complex.ofReal_re]
  simp [e]
  ring

end BoundaryDomains.Controller
