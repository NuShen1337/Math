import Theoretical.Foundations.MagicSquare.MagicClassical
import Theoretical.Foundations.MagicSquare.MagicMeasurements

/-! # The three independence parameters of the twenty-four-vertex square -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem vertex_count : Fintype.card Vertex = 24 := by
  simp [Vertex,Context,Answer]

theorem magic_square (F : Coeff) :
    Fintype.card Vertex = 24 ∧ graph.indepNum = 5 ∧
    Flips.Measurements F graph rows ∧ Flips.quantumNumber F graph = 6 ∧
    Fits F graph.Adj 0 table ∧ totalRank table = 24 ∧
    optimum F graph.Adj 4 0 = 6 ∧ strict F graph.Adj = 6 ∧
    ∀ (d : ℕ) (P : Table Vertex d), Fits F graph.Adj 0 P → totalRank P ≤ 6*d :=
  ⟨vertex_count,independence,six_measurements F,quantum F,table_fits F,
    packing_rank,order_four F,all_orders F,fun _ _ hp => rank_bound hp⟩

end BoundaryDomains.Magic
