import Theoretical.Foundations.Unitary.VectorSplit

/-! # Volume I, Lemma 18.2 for any complex unitary representation -/

noncomputable section
namespace BoundaryDomains.VectorAction

open Forms Finset
open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G X Y : Type} [Group G] [Group X] [Group Y]
variable {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {i : X →* G} {j : Y →* G} {c : Y → X →* G}
variable {v w : H}

variable [Fintype X] [Fintype Y]

theorem mean_norm (hc : CentralPair i j c) {p m : ℕ} (hp : Nat.Prime p)
    (hn : Fintype.card Y = p^m) (hx : Fixed (ρ.comp i) v) (ho : Away ρ v) :
    ‖mean (ρ.comp j) v‖ ≤ (Real.sqrt p)⁻¹ * ‖v‖ := by
  have ht : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr ht)]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt ht.le]
  exact projection_bound hc hp hn hx ho

theorem group_angle (hc : CentralPair i j c) {p m : ℕ} (hp : Nat.Prime p)
    (hn : Fintype.card Y = p^m) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (hx : ∀ x, ρ (i x) v = v) (hy : ∀ y, ρ (j y) w = w)
    (ho : ∀ u, (∀ g, ρ g u = u) → ⟪v,u⟫_ℂ = 0) :
    ‖⟪v,w⟫_ℂ‖ ≤ (Real.sqrt p)⁻¹ * ‖v‖ * ‖w‖ := by
  have hi : Fixed (ρ.comp i) v := fixed_iff.mpr hx
  have hj : Fixed (ρ.comp j) w := fixed_iff.mpr hy
  have hu : Away ρ v := fun u h => ho u (fixed_iff.mp h)
  rw [← mean_inner hj v]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (mean_norm hc hp hn hi hu) (norm_nonneg _))

end BoundaryDomains.VectorAction
