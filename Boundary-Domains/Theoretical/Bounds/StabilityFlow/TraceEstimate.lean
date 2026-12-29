import Theoretical.Bounds.Flow.MassBounds
import Theoretical.Bounds.Weights.GramLower
import Theoretical.Foundations.Corners.CornerRead

/-! # Trace bounds with the rank of the support in place of the ambient order -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem projection_pair (hp : IsProjection R) (J : Square d) :
    pair R J ≤ R.rank * ‖J‖ := by
  obtain ⟨A,ha,hA⟩ := hp.basis
  have he := (Bounds.trace_le (Aᴴ * J * A)).trans
    (mul_le_mul_of_nonneg_left (frame_squeeze ha J) (Nat.cast_nonneg _))
  rw [pair,conjTranspose_one,Matrix.one_mul,trace_mul_comm,← Matrix.mul_assoc,hA] at he
  rwa [pair,hp.hermitian]

theorem mass_pair (hp : ∀ i, IsProjection (P i)) (J : Square d) :
    pair (mass P) J ≤ totalRank P * ‖J‖ := by
  rw [pair_comm,mass,pair_sum,totalRank,Nat.cast_sum,Finset.sum_mul]
  exact sum_le_sum fun i _ => (pair_comm _ _).trans_le (projection_pair (hp i) J)

theorem trace_distance {S : Table V d} (hp : ∀ i, IsProjection (P i))
    (hs : ∀ i, IsProjection (S i)) :
    (mass P * mass P).trace.re - (mass S * mass S).trace.re ≤
      ((totalRank P:ℝ)+totalRank S) * ‖mass P-mass S‖ := by
  have h := add_le_add (mass_pair hp (mass P-mass S)) (mass_pair hs (mass P-mass S))
  rw [pair_sub,pair_sub,pair_comm (mass S) (mass P),← add_mul] at h
  have h₁ : pair (mass P) (mass P) = (mass P * mass P).trace.re := by
    rw [pair,mass_star (fun i => (hp i).hermitian)]
    rfl
  have h₂ : pair (mass S) (mass S) = (mass S * mass S).trace.re := by
    rw [pair,mass_star (fun i => (hs i).hermitian)]
    rfl
  rw [← h₁,← h₂]
  linarith

end BoundaryDomains.Bounds.Flow
