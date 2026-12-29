import Paper.Inverse.CostSwitching.LayerConversion
import Paper.Inverse.CostSwitching.ProgramLayers
import Paper.Inverse.JointCosts.JointAssembly

/-! # Two independent costs and a neutral component that forbids strict attainment -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

variable {J A I B : Type} [Fintype J] [Fintype I]

theorem two_cost_layers (siegel : SiegelFourSquares) (P : J → Expr A) (R : I → Expr B)
    (hu : ∀ F : Coeff, best F P 0 = u) (hv : ∀ F : Coeff, best F R 0 = v)
    (L : Curve) (r : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (T : SimpleGraph Y) (Q : ℕ),
      T.Connected ∧ T.IsRegularOfDegree 3 ∧ r ≤ T.girth ∧
      CostLayer L T Q u v ∧ LowerWindow L T Q ∧
      ∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F T.Adj d 0 ≤ strict F T.Adj - 1/d := by
  obtain ⟨V,i,G,q,hg⟩ := arithmetic_layer siegel L P hu
  obtain ⟨W,j,H,k,hh⟩ := limiting_layer siegel L R hv
  obtain ⟨U,l,T,n,C,s,ht⟩ := Compiler.program_realization siegel (neutral L.p L.q)
  obtain ⟨hn,hl,_⟩ := clock_component (L:=L) ht
  have h₁ := hg.add hh
  have h₂ := h₁.add hn.layer
  have h₃ := h₁.lower hn.layer hl
  simp only [zero_add,add_zero] at h₂
  obtain ⟨Y,y,X,t,b,c,hc,hd,he,hf,hx,hy⟩ := h₂.cubic h₃ r
  refine ⟨Y,y,X,_,hc,hd,he,hx,hy,?_⟩
  intro F d h
  have hv' : strict F T.Adj = n := by
    linarith [ht.strictValue F,(neutral_endpoints F L.hq L.hp.le).1]
  exact strict_neutral_loss F hf hv' h (clock_no_full (L:=L) ht F d)

end BoundaryDomains.Joint
