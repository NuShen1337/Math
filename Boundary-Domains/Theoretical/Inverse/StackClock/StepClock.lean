import Theoretical.Inverse.StackClock.AdvanceLayer

/-! # The shift cost is independent of the number of layers -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem failed_clock (p : ℚ) (d n : ℕ) (i : Bool) :
    ((stack p d (n+1)).H*(stack p d (n+1)).tail i -
      (p:ℂ) • ((stack p d (n+1)).tail i * (stack p d (n+1)).H)).rank ≤ d := by
  induction n with
  | zero =>
    rw [stack,advance_clock]
    exact low_rank _ _
  | succ n ih =>
    rw [stack,advance_clock,show (stack p d (n+1)).H*(stack p d (n+1)).head i =
      (stack p d (n+1)).head i from initial_clock _ _ _,sub_self,smul_zero,
      ← quad_pair,pair_rank,rank_zero,zero_add]
    exact (scaled_rank _ _).trans ih

end BoundaryDomains.Controller
