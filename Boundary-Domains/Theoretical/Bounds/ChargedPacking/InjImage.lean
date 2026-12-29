import Theoretical.Bounds.RankFace.TraceDefect

/-! # The kernel of a rectangular matrix and its transported projection -/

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

theorem kernel_frame (B : Block ℂ d k) :
    ∃ Q : Square k, IsProjection Q ∧ B*Q = 0 ∧ B.rank + Q.rank = k := by
  obtain ⟨P,_,hp,_,_,ha,_,hr⟩ := range_matrix (F:=.complex) (A:=Bᴴ)
    (by intro i j; simp [Coeff.admits])
  have hc := complement hp
  refine ⟨1-P,hc,?_,?_⟩
  · have h : (1-P)*Bᴴ = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,ha,sub_self]
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hc.hermitian,conjTranspose_zero]
      using congrArg conjTranspose h
  have h : P.trace + (1-P).trace = (1 : Square k).trace := by
    rw [← trace_add,add_sub_cancel]
  rw [hp.trace_eq_rank,hc.trace_eq_rank,hr,rank_conjTranspose,trace_one,Fintype.card_fin] at h
  exact_mod_cast h

theorem image_projection {Z : Block ℂ n k} {Q : Square k} (hz : Zᴴ*Z = 1)
    (hq : IsProjection Q) : IsProjection (Z*Q*Zᴴ) ∧ (Z*Q*Zᴴ).rank = Q.rank := by
  have hp : IsProjection (Z*Q*Zᴴ) := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hq.hermitian,
        ← Matrix.mul_assoc]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Z*Q) Zᴴ,hz,Matrix.mul_one,
      Matrix.mul_assoc Z Q Q,hq.idem]
  refine ⟨hp,?_⟩
  have ht := hp.trace_eq_rank
  rw [trace_mul_comm,← Matrix.mul_assoc,hz,Matrix.one_mul,hq.trace_eq_rank] at ht
  exact_mod_cast ht.symm

end BoundaryDomains.Bounds.Budget
