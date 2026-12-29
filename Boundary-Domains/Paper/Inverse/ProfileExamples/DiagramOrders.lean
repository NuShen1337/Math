import Paper.Inverse.ProfileExamples.ThreeProfiles
import Paper.Inverse.AlgebraicInput.RootDiagram

/-! # All three order families on the graph printed from isolating data -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Clock
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {L : Curve}
  {F : Coeff} {z c C : ℝ} {d j Q : ℕ}

open Isolator Program

theorem diagram_orders (siegel : Factor.SiegelFourSquares) {A B : Data} {u v : ℝ} {α : ℚ}
    (hu : Defines A u) (hu₀ : 0 ≤ u) (hv : Defines B v) (hv₀ : 0 ≤ v)
    (hα : 0 < α) (hβ : α < 1) (r : ℕ) :
    ∃ (ha : Terminates (bracket A)) (hb : Terminates (bracket B)),
    let Z := diagram A B ha hb α r
    let X := Z.1.G
    let Q := Z.2
    ∃ (L : Curve) (c C : ℝ), exponent L.p L.q = (α:ℝ) ∧
      X.Connected ∧ X.IsRegularOfDegree 3 ∧ r ≤ X.girth ∧
      strict .rational X.Adj = Q-u-v ∧ strict .complex X.Adj = Q-v ∧
      (∀ F, soft F X.Adj = Q) ∧ 0 < c ∧ 0 < C ∧
      ∀ F : Coeff,
        (∀ j : ℕ, 0 < j →
          L.depthCost j < L.heightCost (2^j) ∧
          c*L.heightCost (2^j) ≤ threshold F X Q (11*2^j) ∧
          threshold F X Q (11*2^j) ≤ C*L.heightCost (2^j) ∧
          Reaches F X.Adj (C*L.heightCost (2^j)) Q (11*2^j)) ∧
        (∀ j : ℕ, 8 ≤ j → let d := 2^j * (2^(j^3)+1)
          L.heightCost d < L.depthCost j ∧
          c*L.depthCost j ≤ threshold F X Q (11*d) ∧
          threshold F X Q (11*d) ≤ C*L.depthCost j ∧
          Reaches F X.Adj (C*L.depthCost j) Q (11*d)) ∧
        (∀ d : ℕ, 0 < d → ¬2 ∣ d → c ≤ threshold F X Q (11*d)) ∧
        ∀ b : ℕ, ∃ d : ℕ, b < d ∧ ¬2 ∣ d ∧
          ∀ z : ℝ, 0 ≤ z → z < c → ¬Reaches F X.Adj z Q (11*d) := by
  let ha := search_terminates hu hu₀
  let hb := search_terminates hv hv₀
  obtain ⟨L,hL,hc,hd,hg,h,hl,_⟩ := diagram_components siegel hu hv hα hβ ha hb r
  obtain ⟨c,C,hf⟩ := profile_law h.upper hl
  refine ⟨ha,hb,L,c,C,hL,hc,hd,hg,h.rat,h.analytic,common_soft h hf,
    hf.lower_pos,hf.upper_pos,fun F => ⟨fun _ => dyadic_orders hf F,
      fun _ => sparse_orders hf F,fun _ hp ho => (odd_orders hf F hp ho).1,?_⟩⟩
  intro b
  obtain ⟨d,hb,ho,_⟩ := odd_unbounded L b
  exact ⟨d,hb,ho,(odd_orders hf F (by omega) ho).2⟩

end BoundaryDomains.Joint
