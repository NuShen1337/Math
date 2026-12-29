import Paper.Foundations.Reader.JointEvents

/-! # The parity condition in the last column -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

variable {D E : Square d}

theorem middle_exchange (A E : Square d) (h : B*D = -(D*B)) :
    (A*B)*(D*E) = -((A*D)*(B*E)) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc B D,h,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc D B,Matrix.mul_assoc A D]

theorem double_exchange (had : A*D = D*A) (hbe : B*E = E*B)
    (hae : A*E = -(E*A)) (hbd : B*D = -(D*B)) :
    (A*B)*(D*E) = (D*E)*(A*B) := by
  have hea : E*A = -(A*E) := by rw [hae,neg_neg]
  rw [middle_exchange _ _ hbd,middle_exchange D B hea,had,hbe]

theorem from_symmetries (ha : Symmetry K A) (hb : Symmetry K B)
    (hd : Symmetry K D) (he : Symmetry K E)
    (hab : A*B = B*A) (hde : D*E = E*D) (had : A*D = D*A) (hbe : B*E = E*B)
    (hae : A*E = -(E*A)) (hbd : B*D = -(D*B)) :
    Complete K (questions K A B D E) := by
  have hf := hd.product he hde
  have hc := ha.product hb hab
  have hg := ha.product hd had
  have hh := hb.product he hbe
  have hdb : D*B = -(B*D) := by rw [hbd,neg_neg]
  have r₁ := joint_resolution ha hb hab
  have r₂ := joint_resolution hd he hde
  have r₃ := joint_resolution hg hh (double_exchange hab hde hae hdb)
  have c₁ := joint_resolution ha hd had
  have c₂ := joint_resolution hb he hbe
  have c₃ := joint_resolution hc hf (double_exchange had hbe hae hbd)
  refine ⟨r₁,r₂,r₃,c₁,c₂,c₃,link_of_sign r₁ c₁ ?_,link_of_sign r₁ c₂ ?_,link_of_sign r₁ c₃ ?_,
    link_of_sign r₂ c₁ ?_,link_of_sign r₂ c₂ ?_,link_of_sign r₂ c₃ ?_,link_of_sign r₃ c₁ ?_,
    link_of_sign r₃ c₂ ?_,link_of_sign r₃ c₃ ?_⟩
  all_goals simp only [questions]
  · rw [joint_first ha,joint_first ha]
  · rw [joint_second _ hb,joint_first hb]
  · rw [← r₁.pair_sign,joint_first ha,joint_second _ hb,joint_first hc]
  · rw [joint_first hd,joint_second _ hd]
  · rw [joint_second _ he,joint_second _ he]
  · rw [← r₂.pair_sign,joint_first hd,joint_second _ he,joint_second _ hf]
  · rw [joint_first hg,← c₁.pair_sign,joint_first ha,joint_second _ hd]
  · rw [joint_second _ hh,← c₂.pair_sign,joint_first hb,joint_second _ he]
  · rw [odd_sign,← r₃.pair_sign,← c₃.pair_sign,joint_first hg,joint_second _ hh,
      joint_first hc,joint_second _ hf,middle_exchange _ _ hdb]

end BoundaryDomains.Reader
