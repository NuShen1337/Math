import Theoretical.Foundations.Unitary.CommutingAverages
import Theoretical.Foundations.Unitary.Exceptional

/-! # The projection estimate without a dimension assumption -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

theorem projection_bound [Fintype X] [Fintype Y] (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card Y = p^m)
    (hx : Fixed (ρ.comp i) v) (ho : Away ρ v) :
    (p:ℝ)*‖mean (ρ.comp j) v‖^2 ≤ ‖v‖^2 := by
  suffices aux : ∀ s : Finset Y, ∀ u : H, Fixed (ρ.comp i) u → Away ρ u →
      (∀ y, y ∉ s → Split ρ c u y) → (p:ℝ)*‖mean (ρ.comp j) u‖^2 ≤ ‖u‖^2 from
    aux univ v hx ho (fun y hy => False.elim (hy (mem_univ y)))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu hv hw
    exact split_bound hc hp hn hu hv (fun y => hw y (notMem_empty _))
  | @insert z s _ ih =>
    intro u hu hv hw
    let Z := mean (ρ.comp (c z)) u
    have hI : Fixed (ρ.comp i) Z := preserves (fun x a => hc.central z x (i a)) hu
    have hP : Away ρ Z := hv.mean_away (c z)
    have hs (y : Y) (hy : y ∉ s) : Split ρ c Z y ∧ Split ρ c (u-Z) y := by
      by_cases he : y=z
      · subst y
        exact split_now _ _ _ _
      · exact split_keep hc (hw y (by simp [he,hy])) z
    have h₁ := ih Z hI hP (fun y hy => (hs y hy).1)
    have h₂ := ih (u-Z) (hu.sub hI) (hv.sub hP) (fun y hy => (hs y hy).2)
    have he : ‖u-Z‖^2 = ‖u‖^2-‖Z‖^2 := energy_deficit _ _
    rw [split_energy hc ρ u z,mul_add]
    exact (add_le_add h₁ h₂).trans (by rw [he];linarith)

end BoundaryDomains.VectorAction
