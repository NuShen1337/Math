import Paper.Inverse.AlgebraicInput.PrintedSwitch

/-! # Cubic regularization preserves the same near-strict sequences -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Real Joint Clock Program CodeGraph
open scoped Classical

variable {A B : Data} {ha : Terminates (bracket A)} {hb : Terminates (bracket B)}
  {D : Diagram} {Q : ℕ} {u v K ρ : ℝ} {L : Curve} {α : ℚ}

theorem diagram_components (siegel : Factor.SiegelFourSquares)
    (hu : Defines A u) (hv : Defines B v) (hα : 0 < α) (hβ : α < 1)
    (ha : Terminates (bracket A)) (hb : Terminates (bracket B)) (r : ℕ) :
    let Z := diagram A B ha hb α r
    ∃ L : Curve, exponent L.p L.q = (α:ℝ) ∧
      Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
      Component L Z.1.G Z.2 u v ∧ LowerWindow L Z.1.G Z.2 ∧
      ∀ F : Coeff, ∀ d : ℕ, 0 < d → optimum F Z.1.G.Adj d 0 ≤ strict F Z.1.G.Adj - 1/d := by
  obtain ⟨hq,hp,he⟩ := clock_parameters hα hβ
  let L : Curve := ⟨(1-α).den,(1-α).num.toNat,hq,hp⟩
  let a := program A ha
  let b := program B hb
  obtain ⟨_,_,hA⟩ := (a.arithmetic.build_spec siegel).1
  obtain ⟨_,_,hB⟩ := (b.limiting.build_spec siegel).1
  obtain ⟨_,_,hC⟩ := ((clockInput α).build_spec siegel).1
  have hg := a.arithmetic_layer L (price_spec hu ha).2.1 hA
  have hh := b.limiting_layer L (price_spec hv hb).2.1 hB
  obtain ⟨hc,hd,hr,h,hl,hs⟩ := Diagram.layer_bounds (D₃ := (clockInput α).diagram) hg hh hC r
  have ha' := arithmetic_near (ha := ha) (D := a.arithmetic.diagram) hu hA
  have hb' := limiting_near (ha := hb) (D := b.limiting.diagram) hv hB
  have hn := (clock_component (L := L) hC).1.near
  refine ⟨L,he,hc,hd,hr,⟨h.rat,h.analytic,h.cap,h.upper,?_⟩,hl,hs⟩
  exact layer_near (D₁ := a.arithmetic.diagram) (D₂ := b.limiting.diagram)
    (D₃ := (clockInput α).diagram) (q₁ := a.arithmetic.quota) (q₂ := b.limiting.quota)
    (q₃ := (clockInput α).quota) ha' hb' hn r

theorem finite_maximum {F : Coeff} {z : ℝ} {d : ℕ}
    (h : envelope F D.G.Adj z = Q) (hm : Minimum F D.G.Adj z Q d) :
    IsGreatest (spectrum F D.G.Adj z) (Q:ℝ) := by
  obtain ⟨hd,P,hp,hs⟩ := hm.hit
  refine ⟨⟨d,hd,P,hp,le_antisymm ((hp.le_envelope hd).trans_eq h) hs⟩,?_⟩
  rintro _ ⟨n,hn,T,ht,rfl⟩
  exact (ht.le_envelope hn).trans_eq h

end BoundaryDomains.Isolator
