import Statement.Bounds.Flow.FlowData
import Theoretical.Bounds.Compression.Energy

/-! # Unitary motion keeps the ranks and the generator is skew-adjoint -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable {Q U : Table V d}

theorem orbit_hermitian (hp : ∀ i, IsProjection (P i)) (U : Table V d) (i : V) :
    (orbit P U i)ᴴ = orbit P U i := by
  rw [orbit,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (hp i).hermitian,Matrix.mul_assoc]

theorem orbit_proj (hp : ∀ i, IsProjection (P i)) (hu : U ∈ frames V d) (i : V) :
    IsProjection (orbit P U i) := by
  refine ⟨orbit_hermitian hp U i,?_⟩
  unfold orbit
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (U i)ᴴ,← Matrix.mul_assoc (U i)ᴴ,
    hu i,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc (U i) (P i),(hp i).idem]

theorem orbit_rank (hp : ∀ i, IsProjection (P i)) (hu : U ∈ frames V d) (i : V) :
    (orbit P U i).rank = (P i).rank := by
  have he := (orbit_proj hp hu i).trace_eq_rank
  unfold orbit at he
  rw [trace_mul_comm,← Matrix.mul_assoc,hu i,Matrix.one_mul,(hp i).trace_eq_rank] at he
  exact_mod_cast he.symm

variable [Fintype V]

theorem mass_star (hh : ∀ i, (Q i)ᴴ = Q i) : (mass Q)ᴴ = mass Q := by
  rw [mass,conjTranspose_sum]
  exact sum_congr rfl fun i _ => hh i

theorem spin_skew (hh : ∀ i, (Q i)ᴴ = Q i) (i : V) :
    (spin Q i)ᴴ = -spin Q i := by
  rw [spin,conjTranspose_smul,star_trivial,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_mul,mass_star hh,hh,← smul_neg,neg_sub]

theorem commutator (hp : ∀ i, IsProjection (Q i)) (i : V) :
    spin Q i * Q i - Q i * spin Q i = velocity Q i := by
  rw [spin,velocity,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc (mass Q) (Q i),← Matrix.mul_assoc (Q i) (Q i),(hp i).idem,
    ← Matrix.mul_assoc (Q i) (mass Q),two_smul ℝ,neg_smul]
  module

end BoundaryDomains.Bounds.Flow
