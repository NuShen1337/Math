import Theoretical.Bounds.Reserve.ColorBlock

/-! # The hard cliques retain both classes of internal distance -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable {g : V → Space d} {z : V → Space q} {c : V → Fin χ} {A : Fin p → Space (p-1)}

theorem equal_sign_length (hp : 1 < p) :
    1 - 2 * reserve p - 2 * (1/2 - reserve p) * (-1 / ((p:ℝ)-1)) =
      1 + 1 / (2 * ((p:ℝ)-1)) := by
  have h₀ : (1:ℝ) < p := by exact_mod_cast hp
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  unfold reserve
  field_simp
  ring

theorem raised_within (hh : 0 ≤ h) (hn : 1 < p) (hp : reserve p ≤ 1/2) (ha : simplexForm A)
    (hg : ∀ v, ‖g v‖ = 1) (hz : ∀ v, ‖z v‖^2 ≤ reserve p / 2)
    (c : V → Fin χ) (v : V) (i j : Label p) :
    ‖raised g z c A h v i - raised g z c A h v j‖^2 = within p h i j := by
  rw [norm_sub_sq_real,raised_norm hh hp ha hg hz,raised_norm hh hp ha hg hz,
    raised_inner hh hp ha hg hz]
  unfold within
  by_cases he : i.1 = j.1
  · rw [ite_eq_left he,ite_eq_left he,he,← sq,sign_sq]
    by_cases he' : i.2 = j.2
    · simp only [he',ite_true]
      ring
    · simp only [ite_eq_right he']
      linarith [equal_sign_length hn]
  · have hs : sign i.1 * sign j.1 = -1 := by
      revert he
      generalize i.1 = x, j.1 = y
      cases x <;> cases y <;> simp [sign]
    rw [ite_eq_right he,ite_eq_right he,hs]
    ring

theorem raised_between (hh : 0 ≤ h) (hp : reserve p ≤ 1/2) (ha : simplexForm A)
    (hg : ∀ v, ‖g v‖ = 1) (hz : ∀ v, ‖z v‖^2 ≤ reserve p / 2)
    {u v : V} (hc : c u ≠ c v) (i j : Label p) :
    ‖raised g z c A h u i - raised g z c A h v j‖^2 =
      between h ⟪g u,g v⟫_ℝ i.1 j.1 - 2 * ⟪z u,z v⟫_ℝ := by
  rw [norm_sub_sq_real,raised_norm hh hp ha hg hz,raised_norm hh hp ha hg hz,
    raised_distinct hh hc]
  unfold between
  ring

end BoundaryDomains.Bounds.Bridge
