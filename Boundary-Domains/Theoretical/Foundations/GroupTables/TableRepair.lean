import Theoretical.Foundations.RankObstruction.RankCost
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Eliminating the common error space of a finite multiplication table -/

noncomputable section
namespace BoundaryDomains.LocalRepair

open Module LinearMap
open RankCost

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G]

theorem mem_family {ι : Type*} {A : ι → End ℂ V} {v : V} :
    v ∈ kernelFamily A ↔ ∀ i, A i v = 0 := by
  simp only [kernelFamily,Submodule.mem_iInf,LinearMap.mem_ker]

theorem common_codim [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] (A : ι → End ℂ V) :
    finrank ℂ V ≤ finrank ℂ (kernelFamily A) + ∑ i, rankOf (A i) := by
  let f := LinearMap.pi (fun i => (A i).rangeRestrict)
  have hk : LinearMap.ker f = kernelFamily A := by
    ext v
    rw [LinearMap.mem_ker,mem_family]
    constructor
    · intro h i
      exact congrArg Subtype.val (congrFun h i)
    · intro h
      funext i
      exact Subtype.ext (h i)
  have hb := f.finrank_range_add_finrank_ker
  rw [hk] at hb
  have h : finrank ℂ (LinearMap.range f) ≤ ∑ i, rankOf (A i) := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [finrank_pi_fintype]
    exact le_rfl
  omega

theorem cost_of_agreement [FiniteDimensional ℂ V] {W : Submodule ℂ V} {A B : End ℂ V}
    (h : ∀ v ∈ W, A v = B v) :
    rankOf (A-B) + finrank ℂ W ≤ finrank ℂ V := by
  have hk : W ≤ LinearMap.ker (A-B) := fun v hv => by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact h v hv
  exact (Nat.add_le_add_left (Submodule.finrank_mono hk) _).trans_eq
    (A-B).finrank_range_add_finrank_ker

theorem trivial_extension (W : Submodule ℂ V) (T : G → End ℂ V)
    (hi : ∀ g v, v ∈ W → T g v ∈ W)
    (ho : ∀ v ∈ W, T 1 v = v)
    (hm : ∀ g h v, v ∈ W → T g (T h v) = T (g*h) v) :
    ∃ ρ : G →* End ℂ V, ∀ g v, v ∈ W → ρ g v = T g v := by
  obtain ⟨U,hU⟩ := W.exists_isCompl
  let P := W.projection U hU
  have hP (v : V) : P v ∈ W := Submodule.projection_apply_mem hU v
  have hfix (v : V) (hv : v ∈ W) : P v = v := Submodule.projection_apply_left hU ⟨v,hv⟩
  let r (g : G) : End ℂ V := T g * P + (1-P)
  have e (g : G) (v : V) : r g v = T g (P v) + (v-P v) := rfl
  have hpr (g : G) (v : V) : P (r g v) = T g (P v) := by
    rw [e,map_add,map_sub,hfix _ (hi g _ (hP _)),hfix _ (hP _),sub_self,add_zero]
  have h1 : r 1 = 1 := by
    apply LinearMap.ext
    intro v
    rw [e,ho _ (hP v),add_sub_cancel]
    rfl
  have hh (g h : G) : r (g*h) = r g * r h := by
    apply LinearMap.ext
    intro v
    change r (g*h) v = r g (r h v)
    rw [e,e,hpr,hm _ _ _ (hP v),e]
    abel
  refine ⟨⟨⟨r,h1⟩,hh⟩,?_⟩
  intro g v hv
  change r g v = _
  rw [e,hfix _ hv,sub_self,add_zero]

theorem mem_common {T : G → End ℂ V} {v : V} :
    v ∈ commonKernel T ↔ ∀ g h, T g (T h v) = T (g*h) v := by
  simp only [commonKernel,mem_family,Prod.forall,residual,LinearMap.sub_apply,
    Module.End.mul_apply,sub_eq_zero]

theorem common_invariant (T : G → End ℂ V) (a : G) (v : V) (hv : v ∈ commonKernel T) :
    T a v ∈ commonKernel T := by
  rw [mem_common] at hv ⊢
  intro g h
  rw [hv,hv,hv,mul_assoc]

theorem direct_repair [FiniteDimensional ℂ V] [Fintype G]
    (T : G → End ℂ V) (ho : T 1 = 1) :
    ∃ ρ : G →* End ℂ V, ∀ g,
      rankOf (ρ g - T g) ≤ ∑ a, ∑ b, rankOf (residual T a b) := by
  obtain ⟨ρ,hρ⟩ := trivial_extension (commonKernel T) T (common_invariant T)
    (by intro v _; rw [ho]; rfl) (fun g h v hv => mem_common.mp hv g h)
  refine ⟨ρ,fun g => ?_⟩
  have ha := common_codim (fun i : G × G => residual T i.1 i.2)
  rw [Fintype.sum_prod_type] at ha
  change finrank ℂ V ≤ finrank ℂ (commonKernel T) + ∑ a, ∑ b, rankOf (residual T a b) at ha
  have hb := cost_of_agreement (W := commonKernel T) (hρ g)
  omega

theorem direct_matrix [Fintype G] {d : ℕ} (T : G → Sq d) (ho : T 1 = 1) :
    ∃ ρ : G →* Sq d, ∀ g,
      (ρ g - T g).rank ≤ ∑ a, ∑ b, (T a * T b - T (a*b)).rank := by
  let e : Sq d ≃ₐ[ℂ] End ℂ (Fin d → ℂ) := Matrix.toLinAlgEquiv'
  obtain ⟨ρ,hρ⟩ := direct_repair (fun g => e (T g)) (by rw [ho,map_one])
  refine ⟨e.symm.toMonoidHom.comp ρ,fun g => ?_⟩
  have h (M : Sq d) : M.rank = rankOf (e M) := rfl
  change (e.symm (ρ g) - T g).rank ≤ _
  simp only [h,map_sub,
    AlgEquiv.apply_symm_apply,map_mul]
  exact hρ g

end BoundaryDomains.LocalRepair
