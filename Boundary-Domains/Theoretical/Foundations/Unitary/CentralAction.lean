import Theoretical.Foundations.Unitary.InvariantMean

/-! # Averaging the central commutators -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

theorem central_shift (hc : CentralPair i j c) (hx : Fixed (ρ.comp i) v) (x : X) (y : Y) :
    act ρ (i x) (act ρ (j y) v) = act ρ (j y) (act ρ (c y x) v) := by
  have he := hx x
  rw [restrict] at he
  rw [← product,hc.swap,mul_assoc,← hc.central y x (j y),product,he,product]

theorem central_mean [Fintype X] (hc : CentralPair i j c) (hx : Fixed (ρ.comp i) v) (y : Y) :
    mean (ρ.comp i) (act ρ (j y) v) = act ρ (j y) (mean (ρ.comp (c y)) v) := by
  rw [mean_subgroup,mean_subgroup,map_smul,map_sum]
  simp only [central_shift hc hx]

theorem passive [Fintype Y] (hc : CentralPair i j c) (hx : Fixed (ρ.comp i) v)
    (ht : ∀ y, Fixed (ρ.comp (c y)) v) :
    Fixed ρ (mean (ρ.comp j) v) := by
  refine generated hc.generate ?_ (mean_fixed _ _)
  intro x
  rw [restrict,mean_subgroup,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [central_shift hc hx,← restrict ρ (c y),ht y x]

theorem exceptional (hc : CentralPair i j c) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) :
    ∃ S : Subgroup Y, ∀ y, y ∈ S ↔ Fixed (ρ.comp (c y)) v := by
  have ho (x : X) : c 1 x = 1 := by
    have he := hc.distrib 1 1 x
    rw [one_mul] at he
    exact mul_left_cancel (show c 1 x * c 1 x = c 1 x * 1 by rw [← he,mul_one])
  let S : Subgroup Y := {
    carrier := {y | Fixed (ρ.comp (c y)) v}
    one_mem' := by intro x;rw [restrict,ho,unit]
    mul_mem' := by
      intro a b ha hb x
      have he := (show Fixed (ρ.comp (c a)) v from ha) x
      rw [restrict] at he
      rw [restrict,hc.distrib,product,he,← restrict]
      exact hb x
    inv_mem' := by
      intro a ha x
      have he := (show Fixed (ρ.comp (c a)) v from ha) x
      rw [restrict] at he
      have hi : c a⁻¹ x = (c a x)⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← hc.distrib,mul_inv_cancel,ho]
      rw [restrict,hi]
      exact fixed_inv he }
  exact ⟨S,fun _ => Iff.rfl⟩

end BoundaryDomains.VectorAction
