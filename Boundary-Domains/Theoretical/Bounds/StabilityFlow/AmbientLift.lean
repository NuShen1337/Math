import Theoretical.Bounds.Flow.Vertical
import Statement.Bounds.Flow.FlowData

/-! # Zero extension preserves projection rank and the normalized reading -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem extend_mul (n : ℕ) (J R : Square d) :
    extend n J * extend n R = extend n (J*R) := by
  unfold extend
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (inc d n)ᴴ,← Matrix.mul_assoc (inc d n)ᴴ,
     inc_iso,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc (inc d n)]

theorem extend_trace (n : ℕ) (J : Square d) : (extend n J).trace = J.trace := by
  rw [extend,trace_mul_comm,← Matrix.mul_assoc,inc_iso,Matrix.one_mul]

theorem extend_projection (n : ℕ) (hp : IsProjection J) :
    IsProjection (extend n J) ∧ (extend n J).rank = J.rank := by
  have hh : IsProjection (extend n J) := by
    constructor
    · rw [extend,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        hp.hermitian,Matrix.mul_assoc]
    rw [extend_mul,hp.idem]
  exact ⟨hh, Nat.cast_injective (R := ℂ)
    (hh.trace_eq_rank.symm.trans ((extend_trace n J).trans hp.trace_eq_rank))⟩

theorem extend_mass (n : ℕ) (P : Table V d) :
    mass (fun i => extend n (P i)) = extend n (mass P) := by
  simp only [mass,extend,Matrix.mul_sum,Matrix.sum_mul]

theorem extend_rank (n : ℕ) (hp : ∀ i, IsProjection (P i)) :
    totalRank (fun i => extend n (P i)) = totalRank P :=
  sum_congr rfl fun i _ => (extend_projection n (hp i)).2

theorem extend_value (n : ℕ) (hp : ∀ i, IsProjection (P i)) (S : Table V d) :
    value (fun i => extend n (P i)) (fun i => extend n (S i)) = value P S := by
  rw [value,value,extend_mass,extend_mul,extend_trace,extend_rank n hp]

end BoundaryDomains.Bounds.Flow
