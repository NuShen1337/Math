import Paper.Bounds.AnchorLength.OrderEnclosures

/-! # Dimension bounds for symmetric relative errors on anchored lengths -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

theorem relative_minima (hb : 0 < b)
    (u : V → Space n) (hu : ∀ v, ‖u v‖ = 1) (hm : ∀ v w, E v w → ⟪u v,u w⟫_ℝ = M v w)
    (hε : ∀ v w, E v w → ε v w ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ v w, E v w → target A b (M v w) v w (s v w).1 (s v w).2 ∈ Set.Icc (1:ℝ) (Φ^2)) :
    B + sInf (gramOrders E M (fun v w => 3*Φ^2*ε v w/(2*b^2))) ≤
      sInf (lengthOrders A b E M ε s) ∧
    sInf (lengthOrders A b E M ε s) ≤
      B + sInf (gramOrders E M (fun v w => ε v w/(2*b^2))) := by
  let lo := fun v w => ε v w/(2*b^2)
  let hi := fun v w => 3*Φ^2*ε v w/(2*b^2)
  have hl (v w) (he : E v w) : 0 ≤ lo v w :=
    div_nonneg (hε v w he).1 (by positivity)
  have hh (v w) (he : E v w) : 0 ≤ hi v w :=
    div_nonneg (mul_nonneg (by positivity) (hε v w he).1) (by positivity)
  have h₁ := small_error hb hε (fun v w he => (hx v w he).1)
  have h₂ := large_error hb hε hx
  have ha : B+n ∈ pointOrders A b E M (scale b lo) s := by
    refine gram_to_point A s hb (g:=u) ⟨hu,?_⟩
    intro v w he
    rw [hm v w he,sub_self,abs_zero]
    exact hl v w he
  rw [← (exact_subtraction A s hb u hu hm hh).2,← (exact_subtraction A s hb u hu hm hl).2]
  exact ⟨Nat.sInf_le (h₂ (Nat.sInf_mem ⟨_,h₁ ha⟩)),Nat.sInf_le (h₁ (Nat.sInf_mem ⟨_,ha⟩))⟩

end BoundaryDomains.Bounds.Anchor
