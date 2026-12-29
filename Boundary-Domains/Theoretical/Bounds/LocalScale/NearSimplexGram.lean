import Statement.Bounds.LocalScale.CloseScale
import Theoretical.Bounds.SoftDistance.MeanSquare

/-! # Double centering the squared-distance matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Matrix Finset Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] {d m Δ s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

theorem center_apply (A : Matrix V V ℝ) (u v : V) :
    (centerMatrix V * A) u v = A u v - (Fintype.card V:ℝ)⁻¹ * ∑ i, A i v := by
  rw [centerMatrix,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  simp [Matrix.mul_apply]

theorem apply_center (A : Matrix V V ℝ) (u v : V) :
    (A * centerMatrix V) u v = A u v - (Fintype.card V:ℝ)⁻¹ * ∑ i, A u i := by
  rw [centerMatrix,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  simp [Matrix.mul_apply]

variable [Nonempty V]

theorem center_identity (X : V → Block ℝ d 1) (u v : V) :
    (centerMatrix V * squaredTable X * centerMatrix V) u v =
      -2*pair (translate X u) (translate X v) := by
  let n := (Fintype.card V:ℝ)
  have hn : n ≠ 0 := by unfold n; positivity
  have hc : ∀ w, (centerMatrix V * squaredTable X) u w =
      energy (translate X u) - 2*pair (translate X u) (translate X w) -
        n⁻¹*(∑ i, energy (translate X i)) := by
    intro w
    have hx : (∑ i, squaredTable X i w) =
        n*energy (translate X w)+∑ i, energy (translate X i) := by
      rw [← centered_distance]
      exact sum_congr rfl fun i _ => by
        change energy (X i-X w) = energy (X w-X i)
        rw [energy_diff,energy_diff,pair_comm]
        ring
    rw [center_apply,hx]
    change energy (X u-X w)-n⁻¹*_ = _
    rw [← translate_diff X,energy_diff]
    field_simp
    ring
  have hp : (∑ i, pair (translate X u) (translate X i)) = 0 := by
    rw [← pair_sum,translate_zero]
    simp [pair]
  rw [apply_center]
  simp only [hc,sum_sub_distrib,← mul_sum,hp,sum_const,card_univ,nsmul_eq_mul]
  change _ - n⁻¹*(n*_ - _ - n⁻¹*(n*_)) = _
  field_simp
  ring

theorem augmentation_pair (X : V → Block ℝ d 1) (u v : V) :
    pair (lifted X u) (lifted X v) =
      pair (translate X u) (translate X v) + 1/(2*Fintype.card V) := by
  have he := lifted_diff X u v
  rw [energy_diff,← translate_diff X,energy_diff (translate X u)] at he
  have hv w : energy (lifted X w) =
      1/(2*Fintype.card V)+energy (translate X w) := by
    rw [lifted,augment_energy,Real.sq_sqrt (by positivity)]
  linarith [hv u,hv v]

theorem center_gram (X : V → Block ℝ d 1) :
    let J := Matrix.of fun _ _ : V => (1:ℝ)
    let C := centerMatrix V
    Matrix.of (fun u v => pair (lifted X u) (lifted X v)) =
      (1/2:ℝ) • (1 : Matrix V V ℝ) - (1/2:ℝ) • (C*(squaredTable X-(J-1))*C) := by
  let J := Matrix.of fun _ _ : V => (1:ℝ)
  have hn : (Fintype.card V:ℝ) ≠ 0 := by positivity
  have hj : centerMatrix V * J = 0 := by
    ext u v
    simp [center_apply,J,hn]
  have hi : centerMatrix V * centerMatrix V = centerMatrix V := by
    nth_rw 2 [centerMatrix]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,hj,smul_zero,sub_zero]
  dsimp only
  rw [Matrix.mul_sub,Matrix.mul_sub,hj,Matrix.mul_one,zero_sub,
    Matrix.sub_mul,Matrix.neg_mul,hi,sub_neg_eq_add]
  ext u v
  rw [Matrix.of_apply,augmentation_pair,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,Matrix.add_apply,center_identity]
  simp only [centerMatrix,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  ring

end BoundaryDomains.Bounds.Local
