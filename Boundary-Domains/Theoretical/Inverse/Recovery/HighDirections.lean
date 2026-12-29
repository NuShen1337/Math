import Theoretical.Inverse.Axes.Retained

/-! # A spectral projection with strict slack even at threshold zero -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Unitary

theorem high_directions (M : Square m) (ht : 0 ≤ t) :
    ∃ L : Square m, ‖L‖*t < 1 ∧ IsProjection (L*M) ∧
      (L*M).rank = badCount M t := by
  obtain ⟨U,hu⟩ := diagonalized M
  obtain ⟨L,hl,hp,hr⟩ := threshold_inverse _ _ hu ht
  let C := conjStarAlgAut ℂ (Square m) U
  have h : C (L * (M * U.val)) = U.val * L * M := by
    unfold C
    rw [conjStarAlgAut_apply,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      U.property.2,Matrix.mul_one,Matrix.mul_assoc]
  have hq : IsProjection (C (L * (M * U.val))) := by
    constructor
    · rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,hp.hermitian]
    · rw [← map_mul,hp.idem]
  refine ⟨U.val*L,?_,h ▸ hq,?_⟩
  · rw [CStarRing.norm_coe_unitary_mul]
    exact hl
  rw [← h]
  have he := hq.trace_eq_rank
  unfold C at he
  rw [conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,Matrix.one_mul,
    hp.trace_eq_rank] at he
  exact (Nat.cast_injective (R:=ℂ) he.symm).trans hr

theorem two_leaks {B : Block ℂ d m} {H : Square d} (hb : Bᴴ*B = 1)
    (h₁ : ‖(1-plane A)*H‖ ≤ z) (h₂ : ‖plane B*H‖ ≤ z) :
    ‖Bᴴ * A * (Aᴴ * H)‖ ≤ 2*z := by
  have h₃ : ‖Bᴴ * H‖ ≤ z := by
    have ht := (l2_opNorm_mul Bᴴ (plane B * H)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (by
        rw [l2_opNorm_conjTranspose];exact frame_contraction hb)).trans h₂)
    rwa [← Matrix.mul_assoc,plane,← Matrix.mul_assoc,hb,Matrix.one_mul] at ht
  have h₄ := (l2_opNorm_mul Bᴴ ((1-plane A)*H)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (by
      rw [l2_opNorm_conjTranspose];exact frame_contraction hb)).trans h₁)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,plane,Matrix.mul_assoc A,← Matrix.mul_assoc Bᴴ A] at h₄
  have hw := norm_sub_le (Bᴴ*H) (Bᴴ*H - Bᴴ*A*(Aᴴ*H))
  rw [sub_sub_cancel] at hw
  linarith

end BoundaryDomains.Compiler
