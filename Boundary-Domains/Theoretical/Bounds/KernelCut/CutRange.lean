import Theoretical.Bounds.KernelPacking.Covariance
import Theoretical.Foundations.Costs.SupportCut
import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Bounds.KernelPacking.FieldGram

/-! # A common factorization for the exact range and the positive threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem cut_range [Fintype I] (C : I → Square s) (hr : 0 < r) :
    ∃ P X : Square s, IsProjection P ∧ ‖(1-P)*spread C*(1-P)‖ ≤ r ∧
      spread C * X = P ∧ ‖X‖ ≤ 1/r := by
  obtain ⟨P,X,hp,hb,he,hx⟩ := support_threshold (spread_positive C) hr
  have ha := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hp.hermitian,(spread_positive C).isHermitian.eq] at ha
  exact ⟨P,Xᴴ,hp,hb,ha,by rwa [l2_opNorm_conjTranspose]⟩

theorem exact_range [Fintype I] {C : I → Square s} (h : ∀ i, Entries F (C i)) :
    ∃ P X : Square s, IsProjection P ∧ Entries F P ∧ ‖(1-P)*spread C*(1-P)‖ ≤ 0 ∧
      spread C * X = P := by
  obtain ⟨P,X,hp,hf,_,ha,hb,_⟩ := Factor.range_matrix (F := F) (A := spread C) (field_spread h)
  exact ⟨P,X,hp,hf,by rw [sub_mul,one_mul,ha,sub_self,zero_mul,norm_zero],hb⟩

theorem expansion [Fintype I] {C : I → Square s} (h : spread C * X = P) (u : Vec s) :
    toEuclideanLin P u =
      ∑ i, toEuclideanLin (C i) (toEuclideanLin (C i)ᴴ (toEuclideanLin X u)) := by
  rw [← h,Cycle.apply_twice,spread,act_sum]
  simp only [Cycle.apply_twice]

end BoundaryDomains.Bounds.Capacity
