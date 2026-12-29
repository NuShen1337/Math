import Theoretical.Foundations.Tables.Edge

/-! # The dimension obstruction on an alternating chain of subspaces -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix Module

variable {k d : ℕ}

theorem kernel_path (A : Fin (k+1) → Square d) (B : Fin k → Square d)
    (hA : ∀ i, IsProjection (A i)) (hB : ∀ i, IsProjection (B i))
    (h : k*d < (∑ i, (A i).rank) + ∑ j, (B j).rank) :
    ∃ x : Fin (k+1) → Fin d → ℂ, x ≠ 0 ∧ (∀ i, A i *ᵥ x i = x i) ∧
      ∀ j : Fin k, x j.castSucc - B j *ᵥ x j.castSucc = x j.succ - B j *ᵥ x j.succ := by
  let R (i : Fin (k+1)) := LinearMap.range (A i).mulVecLin
  let L (i : Fin k) := LinearMap.ker (B i).mulVecLin
  have hsize : finrank ℂ ((i : Fin k) → L i) < finrank ℂ ((i : Fin (k+1)) → R i) := by
    rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype]
    have he : (∑ i, (B i).rank) + (∑ i, finrank ℂ (L i)) = k*d := by
      rw [← Finset.sum_add_distrib]
      have hf (i : Fin k) : (B i).rank + finrank ℂ (L i) = d := by
        simpa [Matrix.rank,L] using (B i).mulVecLin.finrank_range_add_finrank_ker
      simp [hf]
    change (∑ i, finrank ℂ (L i)) < ∑ i, (A i).rank
    omega
  let f : ((i : Fin (k+1)) → R i) →ₗ[ℂ] ((i : Fin k) → L i) :=
    { toFun := fun x i =>
        let v := (x i.castSucc).val - (x i.succ).val
        ⟨v - (B i).mulVecLin v,by
          rw [LinearMap.mem_ker,map_sub,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
            mulVec_mulVec,(hB i).idem,sub_self]⟩
      map_add' := by
        intro a b
        funext i
        apply Subtype.ext
        simp only [Pi.add_apply,Submodule.coe_add,map_sub,map_add]
        abel
      map_smul' := by
        intro r a
        funext i
        apply Subtype.ext
        simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,map_sub,map_smul,smul_sub] }
  have hn : ¬Function.Injective f := fun hi =>
    not_le.mpr hsize (LinearMap.finrank_le_finrank_of_injective hi)
  have hex : ∃ y, f y = 0 ∧ y ≠ 0 := by
    by_contra! hf
    apply hn
    intro x y hxy
    exact sub_eq_zero.mp (hf (x-y) (by rw [map_sub,hxy,sub_self]))
  obtain ⟨y,hy,hnz⟩ := hex
  refine ⟨fun i => (y i).val,?_,?_,?_⟩
  · intro he
    apply hnz
    funext i
    exact Subtype.ext (congrFun he i)
  · intro i
    obtain ⟨w,hw⟩ := (y i).property
    change A i *ᵥ (y i).val = (y i).val
    rw [← hw,Matrix.mulVecLin_apply,mulVec_mulVec,(hA i).idem]
  · intro i
    have hi := congrArg Subtype.val (congrFun hy i)
    change (y i.castSucc).val - (y i.succ).val -
      (B i).mulVecLin ((y i.castSucc).val - (y i.succ).val) = 0 at hi
    rw [map_sub,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,sub_eq_zero] at hi
    rw [sub_eq_sub_iff_add_eq_add] at hi ⊢
    exact hi.trans (add_comm _ _)

end BoundaryDomains.Cycle
