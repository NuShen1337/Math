import Paper.Inverse.CommonKernel.JointSubspaces
import Paper.Inverse.CommonKernel.JointGraph

/-! # The unweighted graph recovers the maximum dimension of a simultaneous kernel -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype V] [Fintype J]

theorem kernel_graph (L : J → Expr V) :
    ∃ (S : Wiring L) (B : ℕ) (G : SimpleGraph ((terminal L).Copies S.design B)),
      S.design.cost * (terminal L).bill < B ∧
      (∀ x y, G.Adj x y ↔ (terminal L).arc S.design B x y ∨ (terminal L).arc S.design B y x) ∧
      ∀ d, 0 < d → IsGreatest (kernelDimensions L d)
        (@optimum _ (copyFintype (terminal L) S.design B) .complex G.Adj
          (Fintype.card (Location L)*d) 0 - (B:ℝ)*controlSize (Wire L) (Probe L) (Wire L)) := by
  obtain ⟨S,B,G,hb,hg,h⟩ := common_kernel_graph L
  exact ⟨S,B,G,hb,hg,fun d hd => greatest_dimension (h d hd)⟩

end BoundaryDomains.Common
