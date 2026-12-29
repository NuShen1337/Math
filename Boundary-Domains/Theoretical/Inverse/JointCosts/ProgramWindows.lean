import Theoretical.Inverse.JointCosts.SmallWindows

/-! # The program and graph windows at each admissible order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

variable {f : J → Expr W}

theorem compiled_cap (h : Compiled f G q K ρ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, envelope .complex G.Adj z ≤ q := by
  filter_upwards [positive,small h.radius] with z hz ht
  exact h.cap hz.le ht

theorem compiled_upper (h : Compiled f G q K ρ) {C : ℝ} (hc : 0 < C)
    (h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d →
      C*L.window d ≤ t → price .complex f d t = 0) : UpperWindow L G q := by
  have hk := zero_lt_one.trans_le h.factor
  refine ⟨K*C,mul_pos hk hc,?_⟩
  filter_upwards [positive,small h.radius,(divide_window hk).eventually h₁] with z hz ht h₂ d hd he
  apply h.write hz.le ht hd
  apply h₂ d hd
  rw [le_div_iff₀ hk,mul_comm _ K,← mul_assoc]
  exact he

theorem compiled_lower (h : Compiled f G q K ρ) {c : ℝ} (hc : 0 < c)
    (h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d →
      price .complex f d t = 0 → c*L.window d ≤ t) : LowerWindow L G q := by
  have hk := zero_lt_one.trans_le h.factor
  refine ⟨c/K,div_pos hc hk,?_⟩
  filter_upwards [positive,small h.radius,(scale_window hk).eventually h₁] with z hz ht h₂ D hg
  obtain ⟨d,hd,rfl,he⟩ := h.read hz.le ht hg
  refine ⟨d,hd,rfl,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hk,mul_comm z]
  exact h₂ d hd he

end BoundaryDomains.Joint
