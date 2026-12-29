import Statement.Bounds.MetricCuts.HighData
import Theoretical.Bounds.SpectralBounds.PositiveCut
import Theoretical.Foundations.Costs.SupportBasis

/-! # The rank of the strict spectral projection counts the eigenvalues above threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

theorem spectral_proj (h : H.PosDef) (p : ℝ) : IsProjection (spectral h p) := by
  let D := Matrix.diagonal (pick p h.isHermitian.eigenvalues)
  let φ := conjStarAlgAut ℂ (Square d) h.isHermitian.eigenvectorUnitary
  have hd : IsProjection D := by
    constructor
    · simp [D,diagonal_conjTranspose,pick]
    · unfold D
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      simp [pick]
  constructor
  · change star (φ D) = φ D
    rw [← map_star]
    exact congrArg φ hd.hermitian
  change φ D * φ D = φ D
  rw [← map_mul,hd.idem]

theorem spectral_rank (h : H.PosDef) (p : ℝ) :
    (spectral h p).rank = above h.posSemidef p := by
  have hr := (spectral_proj h p).trace_eq_rank
  rw [spectral,conjStarAlgAut_apply,trace_mul_comm,← Matrix.mul_assoc,coe_star_mul_self,
    Matrix.one_mul,trace_diagonal] at hr
  simp only [pick,← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one] at hr
  exact Nat.cast_injective (R := ℂ) hr.symm

theorem spectral_frame (h : H.PosDef) (w : ℝ) :
    ∃ U : Block ℂ d (height h w), Uᴴ * U = 1 ∧ U * Uᴴ = spectral h (Real.exp w) := by
  rw [height,← spectral_rank h]
  exact (spectral_proj h _).basis

theorem height_le (h : H.PosDef) (w : ℝ) : height h w ≤ d := by
  rw [height,← spectral_rank h]
  simpa using (spectral h (Real.exp w)).rank_le_card_height

end BoundaryDomains.Bounds.Flow
