import Paper.Foundations.MagicSquare.SquareValues
import Paper.Foundations.Chains.Pairing
import Paper.Foundations.FiberWindow.WindowEmbedding

/-! # Fifty-five bits with classical value ten and projective value twelve -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open Flips

theorem square_bits : Fintype.card (Slot (Fintype.card Vertex)) = 55 := by
  rw [slot_count,vertex_count]
  decide

theorem four_dimensions (F : Coeff) :
    projective F (rules (Fintype.card Vertex)) (output (labelGraph graph)) 4 = 12 := by
  have he := (exact_embedding (labelGraph graph)).2.2.2.2.2.2.2.2 F 4
  change optimum F (conflict (rules _) (output (labelGraph graph))).Adj 4 0 = _ at he
  obtain ⟨ha,hb⟩ := endpoint_bits (labelGraph graph)
  rw [projective]
  erw [he]
  rw [label_optimum,order_four,ha,hb]
  norm_num

theorem square_clock (F : Coeff) :
    let n := Fintype.card Vertex
    let g := output (labelGraph graph)
    Fintype.card (Slot n) = 55 ∧ Acyclic (rules n) ∧ delta g = 0 ∧
      alternation (rules n) g = 10 ∧
      quantumNumber F (conflict (rules n) g) = 6 ∧
      projective F (rules n) g 4 = 12 ∧ projectedAlt F (rules n) g = 12 := by
  obtain ⟨he,hv⟩ := label_values graph
  obtain ⟨f,h,_⟩ := by_number graph
  obtain ⟨ha,hb⟩ := endpoint_bits (labelGraph graph)
  refine ⟨square_bits,acyclic _,?_,?_,?_,four_dimensions F,?_⟩
  · rw [delta,ha,hb]
    rfl
  · rw [classical_clock,he,independence]
  · exact ((exact_embedding (labelGraph graph)).2.2.2.2.2.2.2.1 F).trans
      (((three_parameters h f).2.1 F).trans (quantum F))
  · rw [(signed_endpoints (labelGraph graph) F).1,(hv F).1,all_orders]
    norm_num

end BoundaryDomains.Magic
