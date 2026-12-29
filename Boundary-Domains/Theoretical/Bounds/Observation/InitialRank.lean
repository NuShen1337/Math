import Theoretical.Bounds.RankFace.VariationSpace
import Theoretical.Bounds.Compression.Energy

import Theoretical.Foundations.RankObstruction.Integral

/-! # The initial span and the sum of the column ranks -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

theorem rank_sum_initial (P : Table V d) : (mass P).rank ≤ totalRank P := by
  unfold mass totalRank
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (RankCost.add _ _).trans (Nat.add_le_add le_rfl ih)

theorem range_mass (hp : ∀ i, IsProjection (P i))
    (hr : IsProjection R) (he : R*mass P = mass P) : ∀ i, R*P i = P i := by
  have hc := complement hr
  have hh : ∑ i, energy ((1-R)*P i) = 0 := by
    have ha : ∑ i, energy ((1-R)*P i) = pair (1-R) (mass P) := by
      rw [mass,pair_sum]
      exact sum_congr rfl fun i _ => overlap hc (hp i)
    rw [ha,pair,hc.hermitian,Matrix.sub_mul,Matrix.one_mul,he,sub_self,trace_zero,
      map_zero]
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s:=univ)
    (f:=fun i => energy ((1-R)*P i)) (fun _ _ => energy_nonneg _)).mp hh i (mem_univ _)
  rwa [energy_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at hz

theorem initial_rank_pos (hp : ∀ i, IsProjection (P i)) (hg : 0 < totalRank P) :
    0 < (mass P).rank := by
  by_contra! h
  have hz : mass P = 0 := Classical.byContradiction fun hn => h.not_gt (positive_rank_of_ne_zero hn)
  have he := range_mass hp (R:=0) ⟨by simp,by simp⟩ (by rw [hz,Matrix.mul_zero])
  have h0 : totalRank P = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have ht := he i
    rw [Matrix.zero_mul] at ht
    rw [← ht,Matrix.rank_zero]
  exact hg.ne' h0

end BoundaryDomains.Bounds.Budget
