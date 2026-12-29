import Theoretical.Inverse.OrderWindow.HalfOrder
import Paper.Inverse.Assembly.Transfer

/-! # The upper comparison over every field at the original order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem dense_upper (h : UpperWindow L G q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ D : ℕ, 0 < D →
      C*L.profile D ≤ z → ∀ F : Coeff, Reaches F G.Adj z q D := by
  obtain ⟨b,hb,he⟩ := h
  let A : ℝ := 2^(L.m+1)
  let C := 2*(b*A)
  have hc : 0 < C := by unfold C A; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [positive,small (half_pos hc),(divide_window (by norm_num : (0:ℝ)<2)).eventually he]
    with z hz hu hs D hd hw F
  have he' : L.profile D < 1 :=
    lt_of_mul_lt_mul_left (by rw [mul_one];exact hw.trans_lt (hu.trans_lt (half_lt_self hc))) hc.le
  obtain ⟨i,hi,rfl⟩ := profile_small hd he'
  rw [profile_multiple] at hw
  have hr : b * L.window i ≤ z/2 := by
    have hg := mul_le_mul_of_nonneg_left (window_halved L hi) hb.le
    apply hg.trans
    rw [← mul_assoc,le_div_iff₀' (by norm_num : (0:ℝ)<2),← mul_assoc]
    exact hw
  have hh := ((hs i hi hr).realify.rational_of_real (half_lt_self hz)).of_rational F
  rwa [show 11*i+11*i = 11*(2*i) by omega] at hh

end BoundaryDomains.Joint
