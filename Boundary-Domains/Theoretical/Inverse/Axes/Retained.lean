import Theoretical.Inverse.Axes.AxisTest
import Theoretical.Foundations.Corners.CornerRead
import Theoretical.Foundations.Costs.CountRules
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Selecting the right singular space at a closed threshold -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem retain (M : Square m) (hz : 0 ≤ z) :
    ∃ E : Square m, IsProjection E ∧ ‖M*E‖ ≤ z ∧ E.rank + badCount M z = m := by
  obtain ⟨B,hb,hr⟩ := spectral_cut M hz
  obtain ⟨E,he,-,-,hx,ht⟩ := field_trim (projection_one m)
    (admits_one_matrix .complex) (A := B) (fun _ _ => trivial)
  rw [rank_one,Fintype.card_fin] at ht
  have hm : ‖M*E‖ ≤ z := by
    have h : (M-B)*E = M*E := by rw [Matrix.sub_mul,hx,sub_zero]
    rw [← h]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he.norm_le_one).trans hb)
  refine ⟨E,he,hm,?_⟩
  have hu : badCount M z ≤ (1-E).rank := by
    apply le_trans _ (rank_mul_le_right M (1-E))
    exact badCount_le_rank (by simpa [Matrix.mul_sub] using hm)
  have hs := Residual.complement_rank he
  omega

theorem compress_projection {E : Square m} (ha : Aᴴ*A = 1) (he : IsProjection E) :
    IsProjection (A*E*Aᴴ) ∧ (A*E*Aᴴ).rank = E.rank ∧ plane A * (A*E*Aᴴ) = A*E*Aᴴ := by
  have hp : IsProjection (A*E*Aᴴ) := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,he.hermitian,
        Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul,← Matrix.mul_assoc E E,he.idem]
  refine ⟨hp,?_,?_⟩
  · apply Nat.cast_injective (R := ℂ)
    rw [← hp.trace_eq_rank,trace_mul_comm,← Matrix.mul_assoc,ha,Matrix.one_mul,he.trace_eq_rank]
  · simp only [plane,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul]

theorem two_isometries {B : Block ℂ d n} {M : Block ℂ m n} (ha : Aᴴ*A = 1)
    (hb : Bᴴ*B = 1) : ‖A*M*Bᴴ‖ ≤ ‖M‖ := by
  have h : ‖Bᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact frame_contraction hb
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (frame_contraction ha))))

theorem final_vertex {B : Block ℂ d m} {M : Square m} {c : ℂ} (ha : Aᴴ*A = 1)
    (hb : Bᴴ*B = 1) (hx : Bᴴ*A = c • M) (hc : ‖c‖ ≤ 1) (hz : 0 ≤ z) :
    ∃ P : Square d, IsProjection P ∧ plane A * P = P ∧ ‖plane B * P‖ ≤ z ∧
      P.rank + badCount M z = m := by
  obtain ⟨E,he,hm,hr⟩ := retain M hz
  obtain ⟨hp,hp',he'⟩ := compress_projection ha he
  refine ⟨_,hp,he',?_,by rwa [hp']⟩
  have hs : plane B * (A*E*Aᴴ) = B*(c • (M*E))*Aᴴ := by
    rw [← Matrix.smul_mul,← hx]
    simp only [plane,Matrix.mul_assoc]
  rw [hs]
  apply (two_isometries hb ha).trans
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hm

end BoundaryDomains.Compiler
