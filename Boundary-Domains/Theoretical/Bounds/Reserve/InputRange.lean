import Theoretical.Bounds.Reserve.Internal

/-! # Aspect bounds on the original lengths including untested pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem target_bound {x : V → Space n} (hx : ∀ v, ‖x v‖ = 1) (u v : V) :
    |targetGram x u v| ≤ 1 := by
  simpa [targetGram,hx] using abs_real_inner_le_norm (x u) (x v)

theorem between_range {t : ℝ} (hh : 0 ≤ h) (ht : |t| ≤ 1) (i j : Bool) :
    1 ≤ between h t i j ∧ between h t i j ≤ 1+h := by
  have hs : |sign i * sign j * t| ≤ 1 := by
    simpa [abs_mul,sign_abs] using ht
  unfold between
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  constructor <;> nlinarith

theorem within_range (hp : 1 < p) (hh : 1 / ((p:ℝ)-1) ≤ h)
    {i j : Label p} (hne : i ≠ j) : 1 ≤ within p h i j ∧ within p h i j ≤ 1+h := by
  unfold within
  split
  · next he =>
    rw [ite_eq_right (show i.2 ≠ j.2 from fun h => hne (Prod.ext he h))]
    have h₀ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
    have he' : 1 / (2 * ((p:ℝ)-1)) = (1 / ((p:ℝ)-1)) / 2 := by field_simp
    constructor <;> linarith [show 0 < 1 / ((p:ℝ)-1) by positivity]
  · have := (reserve_small hp hh).1
    constructor <;> linarith [reserve_pos (by omega : 0 < p)]

theorem length_interval {x y t e z : ℝ} (hx : 1 ≤ x)
    (hy : y-x = h/2 * (z-t)) (ht : |t| ≤ z) (hh : 0 ≤ h)
    (he : h*z ≤ 2*e) : x ≤ y ∧ y ≤ (1+e)^2 * x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have he' : 0 ≤ 2*e := (mul_nonneg hh (by linarith : 0 ≤ z)).trans he
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sq_nonneg e) (show 0 ≤ x by linarith)]

end BoundaryDomains.Bounds.Bridge
