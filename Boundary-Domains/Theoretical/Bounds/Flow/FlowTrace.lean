import Theoretical.Bounds.Flow.Spinning

/-! # The off-diagonal energy in one summand of the trace derivative -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable {J L R : Square d}

theorem both_sides (hl : IsProjection L) (hr : IsProjection R) (J : Square d) :
    energy (L * J * R) = pair J (L * J * R) := by
  have he : L * (L * J * R) = L * J * R := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl.idem]
  have hf : (L * J * R) * R = L * J * R := by
    rw [Matrix.mul_assoc,hr.idem]
  rw [energy,pair,pair,conjTranspose_mul,conjTranspose_mul,hl.hermitian,hr.hermitian,
    Matrix.mul_assoc R,trace_mul_comm R,Matrix.mul_assoc (Jᴴ * L),hf,Matrix.mul_assoc,he]

theorem shift_pair (hh : Jᴴ = J) (R : Square d) :
    pair J (R * J) = pair J (J * R) := by
  rw [pair,pair,hh,← Matrix.mul_assoc J R,trace_mul_comm (J*R)]

theorem trace_drop (hh : Jᴴ = J) (hp : IsProjection R) :
    pair J ((-(1/2):ℝ) • (J*R+R*J - (2:ℝ) • (R*J*R))) = -energy ((1-R)*J*R) := by
  rw [both_sides (complement hp) hp,pair_smul,pair_sub,pair_add,pair_smul,
    shift_pair hh,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,pair_sub]
  ring

theorem summed_drop [Fintype V] {Q : Table V d} (hp : ∀ i, IsProjection (Q i)) :
    ∑ i, pair (mass Q) (velocity Q i) = -dissipation Q := by
  rw [dissipation,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => trace_drop (mass_star fun j => (hp j).hermitian) (hp i)

end BoundaryDomains.Bounds.Flow
