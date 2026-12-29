import Theoretical.Foundations.GroupTables.TableRepair

/-! # Repair from the rows of a generating set -/

noncomputable section
namespace BoundaryDomains.LocalRepair

open Module LinearMap
open RankCost

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G] {S : Type*}

theorem generator_action (s : S → G) (T : G → End ℂ V)
    {v : V} (hv : v ∈ rowKernel s T) (w : List S) (h : G) :
    (w.map (T ∘ s)).prod (T h v) = T ((w.map s).prod*h) v := by
  have he (i : S) (a : G) : T (s i) (T a v) = T (s i * a) v := by
    have hh := mem_family.mp hv (i,a)
    exact sub_eq_zero.mp hh
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,Function.comp_apply,Module.End.mul_apply]
    rw [ih,he,mul_assoc]

theorem orbit_extension (s : S → G) (hs : Generates s)
    (T : G → End ℂ V) (ho : T 1 = 1) :
    ∃ ρ : G →* End ℂ V, ∀ g v, v ∈ rowKernel s T → ρ g v = T g v := by
  classical
  choose w hw using hs
  let A (g : G) := ((w g).map (T ∘ s)).prod
  let U := {y : V | ∃ h v, v ∈ rowKernel s T ∧ y = T h v}
  let W := Submodule.span ℂ U
  have act (g h : G) (v : V) (hv : v ∈ rowKernel s T) :
      A g (T h v) = T (g*h) v := by
    unfold A
    rw [generator_action s T hv,hw]
  have stab (g : G) : W ≤ W.comap (A g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h,v,hv,rfl⟩
    change A g (T h v) ∈ W
    rw [act _ _ _ hv]
    exact Submodule.subset_span ⟨g*h,v,hv,rfl⟩
  have idW : W ≤ LinearMap.ker (A 1 - 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h,v,hv,rfl⟩
    change A 1 (T h v) - T h v = 0
    rw [act _ _ _ hv,one_mul,sub_self]
  have mulW (g h : G) : W ≤ LinearMap.ker (A g * A h - A (g*h)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,v,hv,rfl⟩
    change A g (A h (T a v)) - A (g*h) (T a v) = 0
    rw [act _ _ _ hv,act _ _ _ hv,act _ _ _ hv,mul_assoc,sub_self]
  obtain ⟨ρ,hρ⟩ := trivial_extension W A (fun g _ hv => stab g hv)
    (fun _ hv => sub_eq_zero.mp (LinearMap.mem_ker.mp (idW hv)))
    (fun g h _ hv => sub_eq_zero.mp (LinearMap.mem_ker.mp (mulW g h hv)))
  refine ⟨ρ,fun g v hv => ?_⟩
  have hh : v = T 1 v := by rw [ho]; rfl
  have hW : v ∈ W := Submodule.subset_span ⟨1,v,hv,hh⟩
  rw [hρ _ _ hW]
  simpa only [ho,Module.End.one_apply,mul_one] using act g 1 v hv

theorem generator_repair [FiniteDimensional ℂ V] [Fintype G] [Fintype S]
    (s : S → G) (hs : Generates s) (T : G → End ℂ V) (ho : T 1 = 1) :
    ∃ ρ : G →* End ℂ V, ∀ g,
      rankOf (ρ g - T g) ≤ ∑ i, ∑ b, rankOf (residual T (s i) b) := by
  obtain ⟨ρ,hρ⟩ := orbit_extension s hs T ho
  refine ⟨ρ,fun g => ?_⟩
  have ha := common_codim (fun i : S × G => residual T (s i.1) i.2)
  rw [Fintype.sum_prod_type] at ha
  change finrank ℂ V ≤ finrank ℂ (rowKernel s T) +
    ∑ i, ∑ b, rankOf (residual T (s i) b) at ha
  have hb := cost_of_agreement (W := rowKernel s T) (hρ g)
  omega

theorem generator_matrix [Fintype G] [Fintype S] {d : ℕ}
    (s : S → G) (hs : Generates s) (T : G → Sq d) (ho : T 1 = 1) :
    ∃ ρ : G →* Sq d, ∀ g,
      (ρ g - T g).rank ≤ ∑ i, ∑ b, (T (s i) * T b - T (s i*b)).rank := by
  let e : Sq d ≃ₐ[ℂ] End ℂ (Fin d → ℂ) := Matrix.toLinAlgEquiv'
  obtain ⟨ρ,hρ⟩ := generator_repair s hs (fun g => e (T g)) (by rw [ho,map_one])
  refine ⟨e.symm.toMonoidHom.comp ρ,fun g => ?_⟩
  have h (M : Sq d) : M.rank = rankOf (e M) := rfl
  change (e.symm (ρ g) - T g).rank ≤ _
  simp only [h,map_sub,AlgEquiv.apply_symm_apply,map_mul]
  exact hρ g

end BoundaryDomains.LocalRepair
