import Theoretical.Bounds.Flow.Spinning

/-! # Lower and upper trace bounds along a rank-preserving curve -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : Table V d}

theorem mass_trace (h : ∀ i, IsProjection (Q i)) : pair (mass Q) 1 = totalRank Q := by
  rw [pair_comm,mass,pair_sum,totalRank,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [pair,(h i).trace_eq_rank]

theorem mass_upper (h : ∀ i, IsProjection (Q i)) :
    energy (mass Q) ≤ Fintype.card V * (totalRank Q:ℝ) := by
  rw [energy,mass,pair_sum]
  have he (j : V) : pair (∑ i, Q i) (Q j) ≤ (totalRank Q:ℝ) := by
    rw [pair_comm,pair_sum,totalRank,Nat.cast_sum]
    exact sum_le_sum fun i _ => (pair_comm _ _).trans_le (overlap_le (h i) (h j))
  simpa using sum_le_sum (s := univ) (fun j _ => he j)

theorem mass_lower (hd : 0 < d) (h : ∀ i, IsProjection (Q i)) :
    (totalRank Q:ℝ)/d * totalRank Q ≤ energy (mass Q) := by
  have hp := energy_nonneg (mass Q + (-(totalRank Q:ℝ) / d) • (1 : Square d))
  have hu : energy (1 : Square d) = d := by simp [energy,pair]
  rw [energy_expand,mass_trace h,hu] at hp
  have hh : (0:ℝ) < d := by positivity
  field_simp at hp ⊢
  nlinarith

theorem rank_bounds (hd : 0 < d) (hr : 0 < totalRank P)
    (h : ∀ i, IsProjection (Q i)) (he : ∀ i, (Q i).rank = (P i).rank) :
    score P ≤ value P Q ∧ value P Q ≤ Fintype.card V := by
  have hs : (mass Q * mass Q).trace.re = energy (mass Q) := by
    rw [energy,pair,mass_star (fun i => (h i).hermitian)]
    rfl
  have ht : totalRank Q = totalRank P := sum_congr rfl fun i _ => he i
  rw [value,hs,score,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),← ht]
  exact ⟨mass_lower hd h,mass_upper h⟩

end BoundaryDomains.Bounds.Flow
