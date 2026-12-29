import Theoretical.Foundations.Unitary.CentralAction
import Theoretical.Foundations.Unitary.OrthogonalMean

/-! # Splitting by successive central averages preserves all earlier summands -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

variable [Fintype X]

omit [Group Y] in
theorem split_now (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (c : Y → X →* G) (v : H) (y : Y) :
    Split ρ c (mean (ρ.comp (c y)) v) y ∧ Split ρ c (v-mean (ρ.comp (c y)) v) y := by
  have hm := (mean_fixed (ρ.comp (c y)) v).mean_eq
  exact ⟨Or.inl hm,Or.inr (by rw [map_sub,hm,sub_self])⟩

theorem split_keep (hc : CentralPair i j c) {y : Y} (hs : Split ρ c v y) (z : Y) :
    Split ρ c (mean (ρ.comp (c z)) v) y ∧ Split ρ c (v-mean (ρ.comp (c z)) v) y := by
  have he := averages_commute ρ (i := c y) (j := c z) (fun x u => hc.central y x (c z u)) v
  rcases hs with ha|ha
  · exact ⟨Or.inl (he.trans (by rw [ha])),Or.inl (by rw [map_sub,he,ha])⟩
  · exact ⟨Or.inr (he.trans (by rw [ha,map_zero])),Or.inr (by rw [map_sub,he,ha,map_zero,sub_zero])⟩

theorem split_energy [Fintype Y] (hc : CentralPair i j c)
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (z : Y) :
    ‖mean (ρ.comp j) v‖^2 = ‖mean (ρ.comp j) (mean (ρ.comp (c z)) v)‖^2 +
      ‖mean (ρ.comp j) (v-mean (ρ.comp (c z)) v)‖^2 := by
  have he := averages_commute ρ (i := c z) (j := j) (fun x y => hc.central z x (j y)) v
  rw [map_sub,← he,energy_deficit]
  ring

end BoundaryDomains.VectorAction
