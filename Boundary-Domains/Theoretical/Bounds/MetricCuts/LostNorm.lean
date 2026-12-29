import Theoretical.Bounds.MetricCuts.MetricTail
import Theoretical.Bounds.Compression.Energy

/-! # The discarded block is small in operator norm -/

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

theorem lost_form (h : H.PosDef) (ha : 0 < a)
    (hb : Bᴴ*H⁻¹*B ≤ b⁻¹ • (1 : Square k)) :
    Bᴴ * (1 - spectral h a) * B ≤ (a*b⁻¹) • (1 : Square k) := by
  have hq := compress_le (outside_le h ha) B
  rw [Matrix.mul_smul,Matrix.smul_mul] at hq
  rw [mul_smul]
  exact hq.trans (smul_le_smul_of_nonneg_left hb ha.le)

theorem lost_gram (hr : IsProjection R) (B : Block ℂ d k) :
    ((1-R)*B)ᴴ * ((1-R)*B) = Bᴴ * (1-R) * B := by
  have hc := complement hr
  rw [conjTranspose_mul,hc.hermitian,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ (1-R) (1-R),
    hc.idem]

theorem lost_norm (h : H.PosDef) (ha : 0 < a) (hb : 0 < b)
    (he : Bᴴ*H⁻¹*B ≤ b⁻¹ • (1 : Square k)) :
    ‖(1-spectral h a)*B‖^2 ≤ a*b⁻¹ := by
  rw [sq,← l2_opNorm_conjTranspose_mul_self]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
    (posSemidef_conjTranspose_mul_self _).nonneg).mpr
  rw [Algebra.algebraMap_eq_smul_one,lost_gram (spectral_proj h a)]
  exact lost_form h ha he

theorem cost_shift (w s : ℝ) :
    Real.exp w * (Real.exp (w+s))⁻¹ = Real.exp (-s) := by
  rw [Real.exp_add,Real.exp_neg,mul_inv]
  field_simp

theorem discarded (h : H.PosDef) (w s : ℝ)
    (he : Bᴴ*H⁻¹*B ≤ (Real.exp (w+s))⁻¹ • (1 : Square k)) :
    ‖(1-spectral h (Real.exp w))*B‖^2 ≤ Real.exp (-s) :=
  (lost_norm h (Real.exp_pos _) (Real.exp_pos _) he).trans_eq (cost_shift w s)

end BoundaryDomains.Bounds.Flow
