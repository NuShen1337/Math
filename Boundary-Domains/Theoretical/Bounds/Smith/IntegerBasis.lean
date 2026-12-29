import Statement.Bounds.LocalIndex.SmithData

/-! # Splitting the image of an integral matrix in Smith coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem smith_columns {N : Submodule ℤ (Fin d → ℤ)}
    (s : Basis.SmithNormalForm N (Fin d) r) :
    ∃ (L : Block ℤ d r) (U : Block ℤ r d), U * L = 1 ∧
      ∀ y : N, (L * diagonal s.a) *ᵥ s.bN.equivFun y = (y : Fin d → ℤ) := by
  let L : Block ℤ d r := Matrix.of fun i j => s.bM (s.f j) i
  let h : (Fin d → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    LinearMap.pi fun i => s.bM.coord (s.f i)
  refine ⟨L,LinearMap.toMatrix' h,?_,?_⟩
  · ext i j
    change (LinearMap.toMatrix' h *ᵥ s.bM (s.f j)) i = _
    rw [LinearMap.toMatrix'_mulVec]
    simp [h,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,Matrix.one_apply,eq_comm]
  · intro y
    have hy := congrArg N.subtype (s.bN.sum_repr y)
    simp only [map_sum,map_smul,Submodule.subtype_apply,s.snf] at hy
    rw [← mulVec_mulVec, Basis.equivFun_apply]
    funext i
    have he := congrFun hy i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    rw [← he]
    simp only [mulVec,dotProduct,L,of_apply]
    apply sum_congr rfl
    intro j _
    simp [diagonal_apply,ite_mul]
    ring

theorem smith_rows (A : Block ℤ d d)
    (s : Basis.SmithNormalForm A.mulVecLin.range (Fin d) r) :
    ∃ (M : Block ℤ r d) (V : Block ℤ d r), M * V = 1 ∧
      ∀ x : Fin d → ℤ, M *ᵥ x = s.bN.equivFun (A.mulVecLin.rangeRestrict x) := by
  let h := s.bN.equivFun.toLinearMap ∘ₗ A.mulVecLin.rangeRestrict
  have hs : Function.Surjective h := by
    intro y
    obtain ⟨x,hx⟩ := s.bN.equivFun.surjective y
    obtain ⟨v,hv⟩ := x.property
    exact ⟨v,(congrArg s.bN.equivFun (show A.mulVecLin.rangeRestrict v = x from
      Subtype.ext hv)).trans hx⟩
  obtain ⟨g,hg⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨LinearMap.toMatrix' h,LinearMap.toMatrix' g,
    by rw [← LinearMap.toMatrix'_comp,hg,LinearMap.toMatrix'_id],
    fun x => LinearMap.toMatrix'_mulVec h x⟩

end BoundaryDomains.Bounds.LocalIndex
