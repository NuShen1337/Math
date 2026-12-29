import Theoretical.Inverse.JointCosts.DyadicCosts
import Paper.Inverse.OrderWindow.TwoAdicLaw
import Paper.Inverse.OrderWindow.OrderRate

/-! # Full maxima on an interval and the price of score slack at zero -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem strict_orders (h : NearStrict G)
    (hg : ∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F G.Adj d 0 ≤ strict F G.Adj - 1/d) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Coeff, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, Minimum F G.Adj 0 (strict F G.Adj-ε) d ∧ 1/ε ≤ (d:ℝ) ∧ (d:ℝ) ≤ C/ε := by
  obtain ⟨C,hC,he⟩ := strict_approx h
  refine ⟨C,hC,?_⟩
  intro F ε hε hu
  obtain ⟨D,hd,hD⟩ := he F ε hε hu
  obtain ⟨d,hv,hh⟩ := hd.exists_minimum
  have h₁ := hh.hit.1
  have hs := ((reaches_iff h₁ le_rfl).mp hh.hit).trans (hg _ _ h₁)
  refine ⟨d,hh,?_,(Nat.cast_le.mpr hv).trans hD⟩
  rw [div_le_iff₀' hε]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < d)).mp (by linarith)

theorem attained_interval (h : Component L G q u v) (hf : ProfileLaw L G q a b) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
      envelope F G.Adj z = q ∧ ∃ d, Reaches F G.Adj z q d := by
  filter_upwards [h.cap,positive] with z he hz F
  obtain ⟨d,hd⟩ := attainable hf F hz
  refine ⟨le_antisymm (le_trans (envelope_le hz.le ?_) he) ?_,d,hd⟩
  · intro D hD P hP
    exact (hP.extend (H:=.complex) (fun _ _ => trivial)).le_envelope hD
  obtain ⟨i,P,hp,hs⟩ := hd
  exact hs.trans (hp.le_envelope i)

theorem common_soft (h : Component L G q u v) (hf : ProfileLaw L G q a b)
    (F : Coeff) : soft F G.Adj = q := by
  obtain ⟨z,hz,he⟩ := (positive.and (attained_interval h hf)).exists
  apply le_antisymm ((soft_le_envelope F G.Adj hz).trans_eq (he F).1)
  refine le_soft fun t ht => ?_
  obtain ⟨_,hi,P,hp,hs⟩ := attainable hf F ht
  exact hs.trans (hp.le_envelope hi)

end BoundaryDomains.Joint
