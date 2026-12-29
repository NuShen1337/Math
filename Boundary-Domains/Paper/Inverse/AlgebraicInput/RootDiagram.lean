import Paper.Inverse.AlgebraicInput.PrintedGirth
import Theoretical.Foundations.Coefficients.Realification

/-! # The numbered cubic graph with both gaps, the least orders and the period law -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Real Joint Clock Program CodeGraph
open scoped Classical

variable {A B : Data} {ha : Terminates (bracket A)} {hb : Terminates (bracket B)}
  {D : Diagram} {Q : ℕ} {u v K ρ : ℝ} {L : Curve} {α : ℚ}

theorem effective_joint (siegel : Factor.SiegelFourSquares)
    (hu : Defines A u) (hu₀ : 0 ≤ u) (hv : Defines B v) (hv₀ : 0 ≤ v)
    (hα : 0 < α) (hβ : α < 1) (r : ℕ) :
    ∃ (ha : Terminates (bracket A)) (hb : Terminates (bracket B)),
    let Z := diagram A B ha hb α r
    let X := Z.1.G
    let Q := Z.2
    ∃ L : Curve, exponent L.p L.q = (α:ℝ) ∧
      X.Connected ∧ X.IsRegularOfDegree 3 ∧ r ≤ X.girth ∧
      strict .rational X.Adj = Q-u-v ∧ strict .gaussian X.Adj = Q-u-v ∧
      strict .complex X.Adj = Q-v ∧ strict .real X.Adj = Q-v ∧
      (∀ F, soft F X.Adj = Q) ∧
      (∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F X.Adj d 0 ≤ strict F X.Adj-1/d) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ F : Coeff, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ d : ℕ, Minimum F X.Adj 0 (strict F X.Adj-ε) d ∧ 1/ε ≤ (d:ℝ) ∧ (d:ℝ) ≤ C/ε) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
        IsGreatest (spectrum F X.Adj z) (Q:ℝ) ∧ ∃ d, Minimum F X.Adj z Q d ∧
          c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(α:ℝ))) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (F : Coeff) (D : ℕ), 0 < D →
        c*L.profile D ≤ threshold F X Q D ∧ threshold F X Q D ≤ C*L.profile D ∧
          Reaches F X.Adj (C*L.profile D) Q D) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff, ∃ k : ℕ,
        LeastPeriod (deficit F X.Adj z Q) (11*2^k) ∧
        c*z^(-periodExponent α) ≤ k ∧ (k:ℝ) ≤ C*z^(-periodExponent α)) := by
  let ha := search_terminates hu hu₀
  let hb := search_terminates hv hv₀
  let Z := diagram A B ha hb α r
  obtain ⟨L,hL,hc,hd,hg,h,hl,hs⟩ := diagram_components siegel hu hv hα hβ ha hb r
  obtain ⟨a,b,hf⟩ := profile_law h.upper hl
  have hra : strict .gaussian Z.1.G.Adj = strict .rational Z.1.G.Adj :=
    (rational_eq_gaussian _ le_rfl).symm
  have hre : strict .real Z.1.G.Adj = strict .complex Z.1.G.Adj :=
    real_eq_complex _ le_rfl
  refine ⟨ha,hb,L,hL,hc,hd,hg,h.rat,hra.trans h.rat,h.analytic,hre.trans h.analytic,
    common_soft h hf,hs,strict_orders h.near hs,?_,
    ⟨a,b,hf.lower_pos,hf.upper_pos,fun F _ hD => fixed_threshold hf F hD⟩,?_⟩
  · obtain ⟨c,C,h₁,h₂,h₃⟩ := log_orders hf
    rw [hL] at h₃
    refine ⟨c,C,h₁,h₂,?_⟩
    filter_upwards [h₃,attained_interval h hf] with z hz ht F
    obtain ⟨d,hm,hbnd⟩ := hz F
    exact ⟨finite_maximum (D := Z.1) (ht F).1 hm,d,hm,hbnd⟩
  · have hh := two_adic_law hf
    rwa [hL] at hh

end BoundaryDomains.Isolator
