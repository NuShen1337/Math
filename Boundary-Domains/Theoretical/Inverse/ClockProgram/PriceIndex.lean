import Theoretical.Inverse.ClockProgram.GateEvaluation
import Statement.Inverse.ClockProgram.RegisterFacts
import Theoretical.Inverse.Dimension.RankCalculus

/-! # Expanding the cost by index, including all repetitions -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

variable [Fintype V] [Fintype I] [Fintype J]

theorem cost_sum (D : Scale R) (M : Local V I J) (p : ℚ) (k : ℕ) (f : Code V → R) :
    ∑ j, D.rk (value f (costs M p k j)) =
      recordCost D M f + (k+4000)*wireCost D M p f := by
  simp only [Charges,Fintype.sum_sum_type,Fintype.sum_prod_type,costs,
    value_payment,value_one,D.rank_one,Fintype.card_unit,Nat.cast_one,one_mul,sum_const,card_univ,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  simp only [show value f (.var coin) = f coin from rfl,recordCost,ledger,wireCost,Fintype.sum_sum_type,Fintype.sum_prod_type]
  ring

theorem cost_join (D : Scale R) (M : Local V I J) (p : ℚ) (k : ℕ) (Y : Bool × Code V → R) :
    ∑ j, D.rk (value Y (program M p k j)) =
      recordCost D M (joinPair Y) + (k+4000)*wireCost D M p (joinPair Y) := by
  simp only [program,value_pair]
  exact cost_sum D M p k (joinPair Y)

theorem tested_cost (D : Scale R) (M : Local V I J) (p : ℚ) (f : Code V → R) :
    Tested D M p (wireCost D M p f) f := by
  intro i
  exact single_le_sum (f:=fun j => D.rk (value f (wiring M p j)))
    (fun _ _ => D.rank_nonneg _) (mem_univ i)

theorem wire_nonneg (D : Scale R) (M : Local V I J) (p : ℚ) (f : Code V → R) :
    0 ≤ wireCost D M p f :=
  sum_nonneg fun _ _ => D.rank_nonneg _

end BoundaryDomains.Controller
