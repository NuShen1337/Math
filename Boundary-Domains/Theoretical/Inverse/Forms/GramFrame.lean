import Theoretical.Inverse.Forms.GramFactor

/-! # Orthonormal bases after a common amplification -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem full_rows {Y : Block ℂ m n} (hy : Y.rank = m) :
    ∃ Z : Block ℂ n m, Y * Z = 1 := by
  apply mulVec_surjective_iff_exists_right_inverse.mp
  apply (LinearMap.range_eq_top (f := Y.mulVecLin)).mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi,Fintype.card_fin]
  exact hy

theorem coisometry {Y : Block ℂ m n} (hy : Y.rank = m) (hp : IsProjection (Yᴴ*Y)) :
    Y*Yᴴ = 1 := by
  obtain ⟨Z,hZ⟩ := full_rows hy
  have he : Zᴴ*Yᴴ = 1 := by rw [← conjTranspose_mul,hZ,conjTranspose_one]
  have h := congrArg (fun X => Zᴴ * X * Z) hp.idem
  simp only [Matrix.mul_assoc,hZ,Matrix.mul_one] at h
  rwa [← Matrix.mul_assoc,he,Matrix.one_mul] at h

theorem amplified_basis (hp : IsProjection A) (hf : ∀ i j, F.admits (A i j)) :
    let k := copies F
    ∃ U : Block ℂ (d*k) (A.rank*k), (∀ i j, F.admits (U i j)) ∧
      Uᴴ*U = 1 ∧ U*Uᴴ = amplify k A := by
  have ha := posSemidef_conjTranspose_mul_self A
  rw [hp.hermitian,hp.idem] at ha
  obtain ⟨Y,hY,he⟩ := gram_factor ha hf
  have hr : Y.rank = A.rank * copies F := by
    rw [← rank_conjTranspose_mul_self,he,amplify_rank _ hp]
  have h : IsProjection (Yᴴ * Y) := by
    rw [he]
    exact map_projection _ (amplify_mul _) (amplify_star _) hp
  refine ⟨Yᴴ,fun i j => Coeff.conj (hY j i),?_,?_⟩
  · rw [conjTranspose_conjTranspose,coisometry hr h]
  · rw [conjTranspose_conjTranspose,he]

end BoundaryDomains.Factor
