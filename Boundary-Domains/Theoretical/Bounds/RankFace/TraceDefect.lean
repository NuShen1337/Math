import Theoretical.Bounds.RankFace.VariationSpace
import Theoretical.Bounds.RankFace.RelativeBound

/-! # Trace bounds the number of saturated eigenvalues -/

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

theorem trace_mono (h : X ≤ Y) : X.trace.re ≤ Y.trace.re := by
  have h' := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  simpa only [trace_sub,Complex.sub_re,sub_nonneg] using h'

theorem trace_corner (hx : 0 ≤ X) (hr : IsProjection R) :
    (R*X*R).trace.re ≤ X.trace.re := by
  have h := (Complex.nonneg_iff.mp (hx.posSemidef.conjTranspose_mul_mul_same
    (1-R)).trace_nonneg).1
  have ht := complement hr
  rw [ht.hermitian,trace_mul_comm,← Matrix.mul_assoc,ht.idem,Matrix.sub_mul,
    Matrix.one_mul,trace_sub,Complex.sub_re,sub_nonneg] at h
  rw [trace_mul_comm,← Matrix.mul_assoc,hr.idem]
  exact h

theorem trace_defect (hx : 0 ≤ X) (hL : 0 < L) :
    (X.rank:ℝ) ≤ (X*(L • (1 : Square d)-X)).rank + X.trace.re/L := by
  let A := L • (1 : Square d)-X
  obtain ⟨P,D,hp,_,_,ha,he,_⟩ := range_matrix (F:=.complex) (A:=A)
    (by intro i j; simp [Coeff.admits])
  have hr := complement hp
  have hz : A*(1-P) = 0 := by
    have hh : Aᴴ = A := by
      dsimp [A]
      rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
        star_trivial,hx.posSemidef.isHermitian.eq]
    have h' : (1-P)*A = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,ha,sub_self]
    simpa only [conjTranspose_mul,hr.hermitian,hh,conjTranspose_zero] using
      congrArg conjTranspose h'
  unfold A at hz
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] at hz
  have ht := trace_corner hx hr
  rw [Matrix.mul_assoc,← hz,Matrix.mul_smul,hr.idem,Matrix.trace_smul,
    hr.trace_eq_rank] at ht
  have hdim : ((1-P).rank:ℝ) ≤ X.trace.re/L := by
    rw [le_div_iff₀ hL,mul_comm]
    simpa using ht
  have h1 : X*P+X*(1-P) = X := by rw [← Matrix.mul_add,add_sub_cancel,Matrix.mul_one]
  have h2 : (X*P).rank ≤ (X*A).rank := by
    rw [← he,← Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  have h3 := RankCost.add (X*P) (X*(1-P))
  rw [h1] at h3
  exact (Nat.cast_le.mpr (h3.trans (Nat.add_le_add h2
    (Matrix.rank_mul_le_right _ _)))).trans (by rw [Nat.cast_add]; exact add_le_add le_rfl hdim)

end BoundaryDomains.Bounds.Budget
