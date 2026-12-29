import Paper.Inverse.CostSwitching.TwoSwitches
import Paper.Inverse.CostSwitching.LayerLaw

/-! # Independent graph gaps for arbitrary real common costs -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

variable {J A I B : Type} [Fintype J] [Fintype I]

theorem independent_programs (siegel : SiegelFourSquares) (P : J → Expr A) (R : I → Expr B)
    (hu : ∀ F : Coeff, best F P 0 = u) (hv : ∀ F : Coeff, best F R 0 = v)
    {α : ℚ} (ha : 0 < α) (hb : α < 1) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      strict .rational A.Adj = Q-u-v ∧ strict .complex A.Adj = Q-v ∧
      (∀ F, soft F A.Adj = Q) ∧
      (∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F A.Adj d 0 ≤ strict F A.Adj-1/d) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
        envelope F A.Adj z = Q ∧ ∃ d, Minimum F A.Adj z Q d ∧
          c*z^(-(α:ℝ)) ≤ log d ∧ log d ≤ C*z^(-(α:ℝ)) := by
  obtain ⟨p,l,hl,hp,he⟩ := clock_ratio ha hb
  let L : Curve := ⟨p,l,hl,hp⟩
  have hL : exponent L.p L.q = (α:ℝ) := he
  obtain ⟨Y,i,X,Q,hc,hd,hg,h,hl',hs⟩ := two_cost_layers siegel P R hu hv L r
  obtain ⟨a,b,hf⟩ := profile_law h.upper hl'
  refine ⟨Y,i,X,Q,hc,hd,hg,h.rat,h.analytic,h.all_soft hf,hs,?_⟩
  obtain ⟨c,C,h₁,h₂,h₃⟩ := log_orders hf
  rw [hL] at h₃
  refine ⟨c,C,h₁,h₂,?_⟩
  filter_upwards [h₃,h.interval hf] with z hz ht F
  exact ⟨ht F,hz F⟩

end BoundaryDomains.Joint
