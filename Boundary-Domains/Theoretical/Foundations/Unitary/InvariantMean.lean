import Theoretical.Foundations.Unitary.VectorAverage

/-! # Invariance under generators and commuting averages -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

theorem generated (hg : Subgroup.closure (Set.range i ∪ Set.range j) = ⊤)
    (hx : Fixed (ρ.comp i) v) (hy : Fixed (ρ.comp j) v) : Fixed ρ v := by
  intro g
  have h : g ∈ Subgroup.closure (Set.range i ∪ Set.range j) := hg.symm ▸ Subgroup.mem_top g
  induction h using Subgroup.closure_induction with
  | mem x h =>
    rcases h with ⟨a,rfl⟩|⟨b,rfl⟩
    · rw [← restrict];exact hx a
    · rw [← restrict];exact hy b
  | one => exact unit _ _
  | mul a b _ _ ha hb => rw [product,ha,hb]
  | inv a _ ha => exact fixed_inv ha

variable [Fintype X]

theorem mean_subgroup (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (i : X →* G) (v : H) :
    mean (ρ.comp i) v = (Fintype.card X:ℂ)⁻¹ • ∑ x, act ρ (i x) v := by
  simp only [mean_apply,restrict]

theorem switch_mean (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {g : G}
    (he : ∀ x, i x * g = g * i x) (v : H) :
    act ρ g (mean (ρ.comp i) v) = mean (ρ.comp i) (act ρ g v) := by
  rw [mean_subgroup,mean_subgroup,map_smul,map_sum]
  simp only [← product,he]

theorem preserves (he : ∀ x y, i x * j y = j y * i x) (h : Fixed (ρ.comp j) v) :
    Fixed (ρ.comp j) (mean (ρ.comp i) v) := by
  intro y
  rw [restrict,switch_mean ρ (fun x => he x y),← restrict ρ j,h y]

theorem averages_commute [Fintype Y] (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (he : ∀ x y, i x * j y = j y * i x) (v : H) :
    mean (ρ.comp i) (mean (ρ.comp j) v) = mean (ρ.comp j) (mean (ρ.comp i) v) := by
  rw [mean_subgroup ρ j,mean_subgroup ρ j,map_smul,map_sum]
  exact congrArg ((Fintype.card Y:ℂ)⁻¹ • ·)
    (sum_congr rfl (fun y _ => (switch_mean ρ (fun x => he x y) v).symm))

end BoundaryDomains.VectorAction
