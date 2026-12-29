import Theoretical.Bounds.Rotation.Mirror

/-! # The plane of the rotation and its reflected inverse -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem mirrored_coeff (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0) (a b : ℝ) :
    mirror e *ᵥ (a • e+b • w) = (-a) • e + b • w := by
  rw [mulVec_add,mulVec_smul,mulVec_smul,mirror_reverse he,mirror_fixed hw,smul_neg,neg_smul]

theorem plane_power (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0) (n : ℕ) :
    ∃ a b : ℝ, (turn e w)^n *ᵥ e = a • e + b • w := by
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,hr⟩ := ih
    rw [pow_succ',← mulVec_mulVec,hr,turn,← mulVec_mulVec,mirrored_coeff he hw,mirror_action]
    let t := 2/((e+w) ⬝ᵥ (e+w))*((e+w) ⬝ᵥ ((-a) • e+b • w))
    refine ⟨-a-t,b-t,?_⟩
    rw [sub_smul,sub_smul,smul_add]
    unfold t
    abel

theorem reversing_power (e w : Fin s → ℝ) (n : ℕ) :
    ((turn e w)^n)ᵀ = mirror e*(turn e w)^n*mirror e := by
  induction n with
  | zero => simp [mirror_sq]
  | succ n ih =>
    have hh : (turn e w)ᵀ * mirror e = mirror e*turn e w := by
      rw [turn,transpose_mul,mirror_symm,mirror_symm,Matrix.mul_assoc]
    rw [pow_succ,transpose_mul,ih,← Matrix.mul_assoc ((turn e w)ᵀ),
      ← Matrix.mul_assoc ((turn e w)ᵀ),hh,Matrix.mul_assoc (mirror e) (turn e w),
      ← pow_succ',← pow_succ]

theorem coordinate_pair (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0)
    (h : (turn e w)^k *ᵥ e = a • e + b • w) :
    ((turn e w)^k)ᵀ *ᵥ e = a • e + (-b) • w := by
  rw [reversing_power,← mulVec_mulVec,mirror_reverse he,mulVec_neg,
    ← mulVec_mulVec,h,mirrored_coeff he hw,neg_add,neg_smul,neg_neg,neg_smul]

theorem plane_value (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0)
    (h : A *ᵥ e = a • e+b • w) : e ⬝ᵥ (A *ᵥ e) = a := by
  rw [h,dotProduct_add,dotProduct_smul,dotProduct_smul,he,hw]
  simp

theorem plane_size (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0)
    (ha : Aᵀ*A = 1) (h : A *ᵥ e = a • e+b • w) : a^2+b^2*(w ⬝ᵥ w) = 1 := by
  have hh := preserve ha e e
  rw [h] at hh
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,he,hw,
    dotProduct_comm w e,smul_eq_mul] at hh
  linarith only [hh]

end BoundaryDomains.Bounds.Congruence
