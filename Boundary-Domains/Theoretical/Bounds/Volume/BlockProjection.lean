import Statement.Bounds.Volume.MetricPath
import Theoretical.Bounds.Compression.Energy
import Theoretical.Foundations.Coefficients.Gram
import Theoretical.Foundations.Coefficients.FieldSupport

/-! # Identifying the projection from its rank and its action on the columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem left_inverse_gram {C : Block ℂ k d} (hc : C * B = 1) :
    (Bᴴ * B).PosDef := by
  apply (posSemidef_conjTranspose_mul_self B).posDef_iff_det_ne_zero.mpr
  apply (isUnit_iff_ne_zero.mp <| gram_unit B ?_)
  apply Matrix.mulVec_injective_iff.mp
  intro x y he
  have hu := congrArg C.mulVec he
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hc,Matrix.one_mulVec,Matrix.one_mulVec] at hu

theorem same_projection (hr : IsProjection R) (hm : IsProjection M)
    (he : R*M = M) (hk : R.rank = M.rank) : R = M := by
  have hd := hr.diff hm he
  apply sub_eq_zero.mp
  apply (energy_zero _).mp
  rw [energy,pair,hd.hermitian,hd.idem,trace_sub,hr.trace_eq_rank,hm.trace_eq_rank,hk,sub_self]
  simp

theorem onto_columns (hr : IsProjection R) (hb : (Bᴴ * B).PosDef)
    (he : R * B = B) (hk : R.rank = k) : R = columnProjection B := by
  have hu := isUnit_iff_ne_zero.mpr hb.det_pos.ne'
  refine same_projection hr (columnProjection_proj B hu) ?_ ?_
  · rw [columnProjection,← Matrix.mul_assoc,← Matrix.mul_assoc,he]
  rw [hk,columnProjection_rank B hu,Fintype.card_fin]

theorem gram_pos {A C : Square d} (ha : A*C = 1) (hb : Bᴴ*B = 1) :
    ((C*B)ᴴ * (C*B)).PosDef := by
  apply left_inverse_gram (C := Bᴴ*A)
  rw [Matrix.mul_assoc,← Matrix.mul_assoc A,ha,Matrix.one_mul,hb]

end BoundaryDomains.Bounds.Flow
