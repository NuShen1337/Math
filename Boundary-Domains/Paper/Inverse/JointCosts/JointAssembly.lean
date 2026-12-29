import Paper.Inverse.JointCosts.CubicComponents
import Paper.Inverse.JointCosts.SwitchGraphs
import Paper.Inverse.Assembly.Joint

/-! # Joint realization before estimating the least order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

open Factor

theorem clock_no_full (h : Compiled (neutral L.p L.q) G q K ρ) (F : Coeff) (d : ℕ) :
    ¬Reaches F G.Adj 0 q d := by
  rintro ⟨hd,P,hp,hs⟩
  obtain ⟨i,hi,_,he⟩ := h.read le_rfl h.radius.le
    ⟨hd,P,hp.extend (fun _ _ => trivial),hs⟩
  rw [mul_zero] at he
  exact (no_exact hi L.hq L.hp .complex).ne' he

theorem realize_three (siegel : SiegelFourSquares) (L : Curve) (r : ℕ)
    (hu : 0 ≤ u) (ha : IsAlgebraic ℚ u) (hv : 0 ≤ v) (hb : IsAlgebraic ℚ v) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ r ≤ A.girth ∧
      Component L A Q u v ∧ LowerWindow L A Q ∧
      ∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F A.Adj d 0 ≤ strict F A.Adj - 1/d := by
  obtain ⟨V,i,G,q,hg⟩ := arithmetic_graph siegel L hu ha
  obtain ⟨W,j,H,k,hh⟩ := limiting_graph siegel L hv hb
  obtain ⟨U,l,T,n,B,s,ht⟩ := Compiler.program_realization siegel (neutral L.p L.q)
  obtain ⟨hn,hl,_⟩ := clock_component (L:=L) ht
  have h₁ := component_sum hg hh
  have h₂ := component_sum h₁ hn
  have h₃ := lower_sum h₁ hn hl
  simp only [zero_add,add_zero] at h₂
  obtain ⟨Y,y,A,p,b,t,hc,hd,he,hf,hx,hy⟩ := regularize r h₂ h₃
  refine ⟨Y,y,A,_,hc,hd,he,hx,hy,?_⟩
  intro F d h
  have hv' : strict F T.Adj = n := by
    linarith [ht.strictValue F,(neutral_endpoints F L.hq L.hp.le).1]
  exact strict_neutral_loss F hf hv' h (clock_no_full (L:=L) ht F d)

end BoundaryDomains.Joint
