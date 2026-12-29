import Statement.Inverse.SeriesGraph.OneSeries
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! # Numbering the output vertices preserves the entire series -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Effective
variable {m : ℕ} {T : ℕ → ℕ} {L : ℕ → Graph} [Fintype V] {U : SimpleGraph V}

theorem OneSeries.numbered (h : OneSeries U m p T L) (e : V ≃ Fin n) :
    OneSeries (label U e).G m p T L := by
  refine ⟨h.positive,h.small,h.dates,h.size,⟨?_,?_,?_⟩,h.tail⟩
  · exact (label_strict U e _).trans h.exactValue.arithmetic
  · exact (label_strict U e _).trans h.exactValue.analytic
  · exact (label_soft U e _).trans h.exactValue.limiting

theorem relabel_cubic (h : OneSeries U m p T L) (hc : U.Connected)
    (hd : U.IsRegularOfDegree 3) (hg : k ≤ U.girth) :
    ∃ Z : Graph, Z.G.Connected ∧ Z.G.IsRegularOfDegree 3 ∧ k ≤ Z.G.girth ∧
      OneSeries Z.G m p T L := by
  let e := Fintype.equivFin V
  let j : (label U e).G ≃g U := ⟨e.symm,Iff.rfl⟩
  exact ⟨label U e,j.connected_iff.mpr hc,fun x => (j.degree_eq x).symm.trans (hd _),
    j.girth_eq.symm ▸ hg,h.numbered e⟩

end BoundaryDomains.Controller
