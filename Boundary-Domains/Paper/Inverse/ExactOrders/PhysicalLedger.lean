import Paper.Inverse.CompilerEstimates.LabeledCosts
import Paper.Inverse.Programs.CostEndpoints

/-! # Field-independent physical orders on the computed graph -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Compiler.SharpCode Compiler Short Program Factor

theorem Input.every_order (A : Input) :
    let K := factor A.expr * 2^107
    let G := A.diagram.G
    let Q := (A.quota : ℝ)
    ∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ 1/2^102 →
      (∀ F, optimum F G.Adj d z ≤ Q) ∧
      (∀ F, Reaches F G.Adj z Q d →
        ∃ X : Table A.V d, Feasible .complex X ∧ numerator A.expr (K*z) X = 0) ∧
      (∀ X : Table A.V d, Feasible .complex X → numerator A.expr (z/K) X = 0 →
        Reaches .complex G.Adj z Q (11*d)) := by
  obtain ⟨_,_,bounds⟩ := A.window_bounds
  have hk : 0 < (11:ℕ) := by decide
  dsimp only
  intro d hd z hz ht
  obtain ⟨cap,get⟩ := table_to_cost hk hd hz (fun m hm => (bounds m hm z hz ht).1)
  refine ⟨fun F => ?_,?_,fun _ hx hc => cost_to_table hk hd hz (bounds d hd z hz ht).2 hx hc⟩
  · obtain ⟨P,hp,hs⟩ := optimum_attained F A.diagram.G.Adj d hz
    rw [← hs]
    exact (hp.extend (H := .complex) (fun _ _ => trivial)).le_optimum.trans cap
  · rintro F ⟨hd,P,hp,hs⟩
    exact get ⟨hd,P,hp.extend (fun _ _ => trivial),hs⟩

theorem Input.physical_accounting (siegel : SiegelFourSquares) (A : Input) :
    let K := factor A.expr * 2^107
    let G := A.diagram.G
    let Q := (A.quota : ℝ)
    Readings G (Q - best .rational A.expr 0) (Q - best .complex A.expr 0)
      (Q - Program.limiting .complex A.expr) ∧
    ∀ d, 0 < d → ∀ z, 0 ≤ z → z ≤ 1/2^102 →
      (∀ F, optimum F G.Adj d z ≤ Q) ∧
      (∀ F, Reaches F G.Adj z Q d →
        ∃ X : Table A.V d, Feasible .complex X ∧ numerator A.expr (K*z) X = 0) ∧
      (∀ X : Table A.V d, Feasible .complex X → numerator A.expr (z/K) X = 0 →
        Reaches .complex G.Adj z Q (11*d)) := by
  obtain ⟨_,hk,bounds,ratRead,ratBuild⟩ := A.compilation_estimates siegel
  obtain ⟨reads,_⟩ := order_accounting (by linarith : 0 < factor A.expr * 2^107)
    (by norm_num : (0 : ℝ) < 1/2^102) bounds ratRead ratBuild
  exact ⟨reads,A.every_order⟩

end BoundaryDomains.CodeGraph
