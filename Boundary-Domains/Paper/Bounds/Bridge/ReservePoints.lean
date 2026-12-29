import Theoretical.Bounds.Reserve.CrossDistance

/-! # A fixed input table with aspect bounded even on untested pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable [Fintype V] {x : V → Space n}

theorem original_points (hΦ : 1 < Φ) (hx : ∀ v, ‖x v‖ = 1) :
    ∃ X : V → Label (width Φ) → Space (n + 2*width Φ*Fintype.card V + 0),
      (∀ u i j, ‖X u i - X u j‖^2 = within (width Φ) (height Φ) i j) ∧
      (∀ u v, u ≠ v → ∀ i j, ‖X u i - X v j‖^2 =
        between (height Φ) (targetGram x u v) i.1 j.1) ∧
      ∀ u v i j, (u,i) ≠ (v,j) → 1 ≤ ‖X u i-X v j‖^2 ∧ ‖X u i-X v j‖^2 ≤ Φ^2 := by
  obtain ⟨hh,_,hh'⟩ := height_bounds hΦ
  obtain ⟨hp,ht⟩ := width_bounds hΦ
  obtain ⟨A,ha⟩ := simplex_exists hp
  obtain ⟨T⟩ := fresh_coordinates n (Fintype.card V) 0 (by omega : 1 ≤ width Φ)
  let z : V → Space 0 := fun _ => 0
  let c := Fintype.equivFin V
  have hz : ∀ v, ‖z v‖^2 ≤ reserve (width Φ) / 2 := by
    have := reserve_pos (by omega : 0 < width Φ)
    intro v
    simp [z]
    positivity
  let X := fun u i => T (raised x z c A (height Φ) u i)
  have hw (u : V) (i j : Label (width Φ)) :
      ‖X u i-X u j‖^2 = within (width Φ) (height Φ) i j := by
    unfold X
    rw [move_points,raised_within hh.le hp (reserve_small hp ht).2 ha hx hz]
  have hb (u v : V) (hne : u ≠ v) (i j : Label (width Φ)) :
      ‖X u i-X v j‖^2 = between (height Φ) (targetGram x u v) i.1 j.1 := by
    unfold X
    rw [move_points,raised_between hh.le (reserve_small hp ht).2 ha hx hz (c.injective.ne hne)]
    simp [z,targetGram]
  refine ⟨X,hw,hb,fun u v i j hne => ?_⟩
  have hle : 1 + height Φ ≤ Φ^2 := by linarith
  by_cases he : u = v
  · subst v
    rw [hw]
    exact (within_range hp ht (fun h => hne (Prod.ext rfl h))).imp_right (·.trans hle)
  · rw [hb u v he]
    exact (between_range hh.le (target_bound hx u v) i.1 j.1).imp_right (·.trans hle)

end BoundaryDomains.Bounds.Bridge
