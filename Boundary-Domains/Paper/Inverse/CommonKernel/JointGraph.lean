import Paper.Inverse.CommonKernel.JointIdeal
import Paper.Inverse.TerminalValues.RepairFormula

/-! # One finite graph for all orders and all the equations on a common subspace -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype V] [Fintype J]

theorem common_kernel_graph (L : J → Expr V) :
    ∃ (S : Wiring L) (B : ℕ) (G : SimpleGraph ((terminal L).Copies S.design B)),
      S.design.cost * (terminal L).bill < B ∧
      (∀ x y, G.Adj x y ↔ (terminal L).arc S.design B x y ∨ (terminal L).arc S.design B y x) ∧
      ∀ d, 0 < d → IsGreatest (kernelScores L d)
        (@optimum _ (copyFintype (terminal L) S.design B) .complex G.Adj (Fintype.card (Location L)*d) 0 -
          (B:ℝ)*controlSize (Wire L) (Probe L) (Wire L)) := by
  obtain ⟨S⟩ := wiring_exists L
  let B := S.design.cost * (terminal L).bill + 1
  have hb : S.design.cost * (terminal L).bill < B := Nat.lt_succ_self _
  obtain ⟨G,hg,hg',_⟩ := terminal_formula (terminal L) S.design (axis_count L) B hb
  refine ⟨S,B,G,hb,hg,fun d hd => ?_⟩
  obtain ⟨δ,hδ,h⟩ := hg' d hd
  rwa [S.ideal_scores hδ rfl hd ⟨_,h.1⟩] at h

end BoundaryDomains.Common
