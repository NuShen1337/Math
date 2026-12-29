import Theoretical.Bounds.RankFace.TraceDefect
import Theoretical.Bounds.RankFace.InteriorRank

/-! # Rank and squared distance at one feasible point -/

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

theorem face_distance (hx : 0 ≤ X) (hu : X ≤ L • (1 : Square d)) (hL : 2 ≤ L)
    (hd : X.trace.re ≤ d) : energy (X-1) ≤ L*d := by
  have he := trace_mono (positive_square_le hx hu)
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at he
  unfold energy pair
  rw [conjTranspose_sub,hx.posSemidef.isHermitian.eq,conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,
    trace_sub,trace_sub,trace_sub]
  change ((X*X).trace-X.trace-(X.trace-(1 : Square d).trace)).re ≤ _
  simp only [Complex.sub_re,trace_one,Fintype.card_fin,Complex.natCast_re]
  nlinarith [(show (0:ℝ) ≤ d from Nat.cast_nonneg _)]

theorem reduce_rank {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (f : Square d →ₗ[ℝ] Z) (hL : 2 ≤ L) :
    ∃ A : Square d, 0 ≤ A ∧ A ≤ L • (1 : Square d) ∧ f A = f 1 ∧
      energy (A-1) ≤ L*d ∧ (A.rank:ℝ) ≤ Real.sqrt (finrank ℝ Z) + d/L := by
  obtain ⟨A,ha,hu,hf,hd,hr⟩ := interior_rank f (by linarith)
  have hp : 0 < L := by linarith
  refine ⟨A,ha,hu,hf,face_distance ha hu hL hd,(trace_defect ha hp).trans
    (add_le_add ?_ (div_le_div_of_nonneg_right hd hp.le))⟩
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast hr

end BoundaryDomains.Bounds.Budget
