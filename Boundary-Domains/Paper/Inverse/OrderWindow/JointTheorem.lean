import Paper.Inverse.OrderWindow.CostAtZero
import Paper.Inverse.JointCosts.JointAssembly

/-! # Two gaps, the joint order law and the least period on one cubic graph -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

open Factor

theorem joint_realization (siegel : SiegelFourSquares)
    (hu : 0 ≤ u) (hu' : IsAlgebraic ℚ u) (hv : 0 ≤ v) (hv' : IsAlgebraic ℚ v)
    {α : ℚ} (ha : 0 < α) (hb : α < 1) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ) (L : Curve),
      exponent L.p L.q = (α:ℝ) ∧ A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      strict .rational A.Adj = Q-u-v ∧ strict .complex A.Adj = Q-v ∧
      (∀ F, soft F A.Adj = Q) ∧
      (∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F A.Adj d 0 ≤ strict F A.Adj-1/d) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ F : Coeff, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ d : ℕ, Minimum F A.Adj 0 (strict F A.Adj-ε) d ∧ 1/ε ≤ (d:ℝ) ∧ (d:ℝ) ≤ C/ε) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
        envelope F A.Adj z = Q ∧ ∃ d, Minimum F A.Adj z Q d ∧
          c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(α:ℝ))) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (F : Coeff) (D : ℕ), 0 < D →
        c*L.profile D ≤ threshold F A Q D ∧ threshold F A Q D ≤ C*L.profile D ∧
          Reaches F A.Adj (C*L.profile D) Q D) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff, ∃ k : ℕ,
        LeastPeriod (deficit F A.Adj z Q) (11*2^k) ∧
        c*z^(-periodExponent α) ≤ k ∧ (k:ℝ) ≤ C*z^(-periodExponent α)) := by
  obtain ⟨p,l,hl,hp,he⟩ := clock_ratio ha hb
  let L : Curve := ⟨p,l,hl,hp⟩
  have hL : exponent L.p L.q = (α:ℝ) := he
  obtain ⟨Y,i,A,Q,hc,hd,hg,h,hl',hs⟩ := realize_three siegel L r hu hu' hv hv'
  obtain ⟨a,b,hf⟩ := profile_law h.upper hl'
  refine ⟨Y,i,A,Q,L,hL,hc,hd,hg,h.rat,h.analytic,common_soft h hf,hs,
    strict_orders h.near hs,?_,⟨a,b,hf.lower_pos,hf.upper_pos,fun F _ hD =>
      fixed_threshold hf F hD⟩,?_⟩
  · obtain ⟨c,C,h₁,h₂,h₃⟩ := log_orders hf
    rw [hL] at h₃
    refine ⟨c,C,h₁,h₂,?_⟩
    filter_upwards [h₃,attained_interval h hf] with z hz ht F
    exact ⟨(ht F).1,hz F⟩
  have hh := two_adic_law hf
  rwa [hL] at hh

end BoundaryDomains.Joint
