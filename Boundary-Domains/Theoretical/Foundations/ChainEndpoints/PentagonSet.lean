import Statement.Foundations.ChainEndpoints.PentagonGraph

/-! # Two nonadjacent odd positions on the five-cycle -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix Finset Real
open scoped Classical Matrix Matrix.Norms.L2Operator

theorem pentagon_set : 2 ≤ pentagonGraph.indepNum := by
  let s : Finset (Vertex 2) := univ.image Sum.inr
  have hs : pentagonGraph.IsIndepSet s := by
    intro u hu v hv _
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    intro h
    exact h.elim id id
  have hc : s.card = 2 := by
    rw [show s = univ.image (Sum.inr : Fin 2 → Vertex 2) from rfl,
      card_image_of_injective _ Sum.inr_injective]
    simp
  exact hc.ge.trans hs.card_le_indepNum

end BoundaryDomains.Cycle
