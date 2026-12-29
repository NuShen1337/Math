import Statement.Inverse.PredualMetric.TracePairing
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-! # The annihilator criterion by separating a nonzero quotient vector -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

theorem annihilator_dense {L : R →ₗ[ℂ] E}
    (h : ∀ f : StrongDual ℂ E, (∀ x, f (L x) = 0) → f = 0) : DenseRange L := by
  change Dense ((LinearMap.range L : Submodule ℂ E) : Set E)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  let S := (LinearMap.range L).topologicalClosure
  let _ : IsClosed ((S : Submodule ℂ E) : Set E) :=
    (LinearMap.range L).isClosed_topologicalClosure
  apply top_unique
  intro y _
  change y ∈ S
  rw [← Submodule.Quotient.mk_eq_zero S]
  obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℂ (S.mkQL y)
  have hh : f.comp S.mkQL = 0 := by
    apply h
    intro x
    have hx : L x ∈ S := (LinearMap.range L).le_topologicalClosure ⟨x,rfl⟩
    have hz : S.mkQL (L x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [ContinuousLinearMap.comp_apply,hz,map_zero]
  have hz : f (S.mkQL y) = 0 := DFunLike.congr_fun hh y
  rw [hz] at hf
  have hr : ‖S.mkQL y‖ = 0 := Complex.ofReal_eq_zero.mp hf.symm
  exact norm_eq_zero.mp hr

theorem strong_dual_ext {x y : E} (h : ∀ f : StrongDual ℂ E, f x = f y) : x=y := by
  obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℂ (x-y)
  rw [map_sub,h f,sub_self] at hf
  have hr : ‖x-y‖ = 0 := Complex.ofReal_eq_zero.mp hf.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp hr)

end BoundaryDomains.Tracial
