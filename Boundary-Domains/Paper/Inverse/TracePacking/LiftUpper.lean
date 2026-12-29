import Paper.Inverse.TracePacking.TotalLift
import Paper.Foundations.Costs.FinitePrice

/-! # The upper bound by finite penalty values, followed by the window infimum -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Tracial Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {E : V → V → Prop} {w : Ultrafilter ℕ}

theorem packed_upper [Fintype V] (hw : (w : Filter ℕ) ≤ atTop)
    {X : V → Tracial.Product w} (h : Packed E X) :
    ∑ v, (tau w (X v)).re ≤ soft .complex E := by
  choose P he hp using fun i => projection_lift (sa (h.proj i)) (sq (h.proj i))
  have hx : Packed E (fun i => quotient w (P i)) := by simp only [he]; exact h
  have ht := score_limit w P hp
  simp only [he] at ht
  apply le_soft
  intro z hz
  have hl := ht.sub ((lifted_error hp hx).const_mul (1/z^2))
  rw [mul_zero,sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [hw (eventually_gt_atTop 0)] with n hn
  exact (rewarded_le_beta E hn (fun i => hp i n) (by positivity)).trans (beta_le_window E hz)

end BoundaryDomains.Free
