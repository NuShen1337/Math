import Theoretical.Foundations.Corners.ResidualAlgebra
import Theoretical.Foundations.Costs.CountRules

/-! # Exact reflection and exact kernel over the input field -/

noncomputable section
namespace BoundaryDomains.Residual

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ} {P U : Square d} {F : Coeff} {t : ℝ}

theorem vertex_count (U : Square d) (ht : 0 ≤ t) :
    badCount (vertex true U) t = badCount (half U) (t/2) := by
  have h := badCount_scalar (1-U) (show (2:ℂ)⁻¹ ≠ 0 by norm_num) ht
  rw [norm_inv, show ‖(2:ℂ)‖ = 2 by norm_num, inv_mul_eq_div] at h
  exact h.symm

theorem reflection_field (hp : ∀ i j, F.admits (P i j)) (i j : Fin d) :
    F.admits (reflect P i j) :=
  Coeff.sub (Coeff.add (hp i j) (hp i j)) (admits_one_matrix F _ _)

theorem complement (hp : IsProjection P) : IsProjection (1-P) :=
  (projection_one d).diff hp (one_mul _)

theorem complement_rank (hp : IsProjection P) : P.rank + (1-P).rank = d := by
  have h := (complement hp).trace_eq_rank
  rw [trace_sub,trace_one,Fintype.card_fin,hp.trace_eq_rank] at h
  have hi : (P.rank:ℂ) + ((1-P).rank:ℂ) = (d:ℂ) := by rw [← h,add_sub_cancel]
  exact_mod_cast hi

theorem reflected_count (whole : Bool) (hp : IsProjection P) (ht : 0 ≤ t) (hu : t < 1) :
    P.rank + badCount (vertex whole (reflect P)) t = d := by
  cases whole with
  | true =>
    rw [vertex_count _ ht,half_reflect,(complement hp).badCount (by linarith) (by linarith)]
    exact complement_rank hp
  | false =>
    change P.rank + badCount (half (reflect P)) t = d
    rw [half_reflect,(complement hp).badCount ht hu]
    exact complement_rank hp

theorem field_kernel (whole : Bool) (hu : U ∈ unitary (Square d))
    (hf : ∀ i j, F.admits (U i j)) :
    ∃ P : Square d, IsProjection P ∧ (∀ i j, F.admits (P i j)) ∧
      P*corrected U = P ∧ corrected U*P = P ∧
      P.rank + badCount (vertex whole U) 0 = d := by
  have ht (i j : Fin d) : F.admits (half U i j) := by
    have hz : F.admits (2:ℂ) := by simpa using F.rational_scalar 2
    exact Coeff.mul (Coeff.inv hz) (Coeff.sub (admits_one_matrix F i j) (hf i j))
  obtain ⟨D,hd,hc,hr⟩ := field_support (F:=F) (A:=(half U)ᴴ)
    (fun i j => Coeff.conj (ht j i))
  have h₁ := congrArg Matrix.conjTranspose (hd.mul_eq_of_range hr.ge)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hd.hermitian] at h₁
  have h₂ : half U * (1-D) = 0 := by rw [mul_sub,mul_one,h₁,sub_self]
  have h₃ := congrArg (fun M : Square d => M*(1-D)) (half_sum hu)
  simp only [add_mul,Matrix.mul_assoc,h₂,mul_zero,add_zero] at h₃
  have h₄ := congrArg Matrix.conjTranspose h₃
  rw [conjTranspose_mul,conjTranspose_conjTranspose,(complement hd).hermitian,
    conjTranspose_zero] at h₄
  refine ⟨1-D,complement hd,fun i j => Coeff.sub (admits_one_matrix F i j) (hc i j),?_,?_,?_⟩
  · rw [corrected,mul_sub,mul_one,← Matrix.mul_assoc,h₄,zero_mul,sub_zero]
  · rw [corrected,sub_mul,one_mul,Matrix.mul_assoc,h₂,mul_zero,sub_zero]
  · have hr' : D.rank = (half U).rank := by
      rw [← rank_conjTranspose (half U),Matrix.rank,Matrix.rank,hr]
    have he : badCount (vertex whole U) 0 = D.rank := by
      rw [hr']
      cases whole with
      | false => exact badCount_at_zero _
      | true => rw [vertex_count _ le_rfl,zero_div,badCount_at_zero]
    rw [he,add_comm]
    exact complement_rank hd

end BoundaryDomains.Residual
