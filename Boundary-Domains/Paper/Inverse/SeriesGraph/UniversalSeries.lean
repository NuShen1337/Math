import Paper.Inverse.SeriesGraph.OneGraph
import Theoretical.Inverse.GraphWords.OneGraphReady
import Theoretical.Inverse.GraphWords.GraphPrinter

/-! # One effective sequence, one cubic graph, and simultaneous values -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Effective Counter
variable {L : ℕ → Graph}

theorem universal_series (siegel : Factor.SiegelFourSquares)
    (hl : Run Zero L) (hs : ∀ i, 0 < (L i).n) (k : ℕ) :
    ∃ (Z : Graph) (m : ℕ) (ρ : ℚ) (T : ℕ → ℕ), Run Zero T ∧
      Z.G.Connected ∧ Z.G.IsRegularOfDegree 3 ∧ k ≤ Z.G.girth ∧ OneSeries Z.G m ρ T L := by
  obtain ⟨p,T,ht,hp⟩ := graph_printer hl hs
  obtain ⟨Y,fy,U,m,hu,hd,hg,he⟩ :=
    one_graph (C:=Counter.engine p) (a:=Counter.tag p) siegel hp (Ultrafilter.of atTop)
      (Ultrafilter.of_le _) k
  obtain ⟨Z,hz⟩ := relabel_cubic he hu hd hg
  exact ⟨Z,m,_,T,ht,hz⟩

end BoundaryDomains.Controller
