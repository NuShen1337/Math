import Theoretical.Bounds.KernelCut.ExactCells
import Theoretical.Bounds.KernelCut.ColumnError
import Theoretical.Bounds.KernelPacking.CountRange
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Projecting onto the kernel over the original coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem kernel_projector (ha : Entries F A) :
    ∃ L : Square s, IsProjection L ∧ Entries F L ∧ A*L = 0 ∧ L.rank = s - A.rank := by
  obtain ⟨P,_,hp,hf,_,he,_,hr⟩ := Factor.range_matrix (F := F) (A := Aᴴ) ha.star
  rw [rank_conjTranspose] at hr
  have h := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hp.hermitian] at h
  have hP : Entries F P := hf
  refine ⟨1-P,Residual.complement hp,(Entries.one F).sub hP,?_,?_⟩
  · rw [mul_sub,mul_one,h,sub_self]
  · have := Residual.complement_rank hp
    omega

theorem strict_rows [Fintype V] {Z : Cells V b k s}
    (hz : ∀ v i, Entries F (Z v i)) (hL : IsProjection L) (hf : Entries F L)
    (h : defect G Z * L = 0) : ∃ R : Table V s, Fits F G 0 R ∧ k * L.rank ≤ b * totalRank R := by
  choose R X hR hF hc he using fun i => exact_range (C := part Z L i)
    (fun a => (hz i a).mul hf)
  have ht : ‖defect G Z * L‖ ≤ 0 := by rw [h,norm_zero]
  refine ⟨R,⟨hR,hF,?_⟩,count_range hL le_rfl ht le_rfl ?_ hR hc⟩
  · intro i j hij
    have hx := retained_norm (hR i) (hR j) (he i) (he j)
      (le_max_left ‖X i‖ ‖X j‖) (le_max_right _ _) (Real.sqrt_nonneg _)
      (part_cross hL le_rfl ht hij)
    simpa using hx
  · simp

end BoundaryDomains.Bounds.Capacity
