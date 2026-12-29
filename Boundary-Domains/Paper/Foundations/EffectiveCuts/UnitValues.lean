import Theoretical.Foundations.EffectiveCuts.BranchLayout
import Paper.Foundations.Clipping.IsolatedBranch
import Paper.Foundations.Clipping.RationalShift

/-! # Finite labels for the unit construction and rational shifts -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem unit_graph_exists : Nonempty UnitGraph := by
  obtain ⟨b,V,f,G,hb,hv,hs,ha⟩ := Clip.unit_available
  let e := Fintype.equivFin V
  refine ⟨label G e,b,hb,hv.map e,?_,?_⟩
  · exact (label_strict G e .complex).trans hs
  · exact (label_soft G e .complex).trans ha

theorem rational_shift_graph {δ : ℚ} (hδ : 0 ≤ δ) :
    ∃ (N : ℕ) (R : Graph), R.a = N + (δ:ℝ) := by
  obtain ⟨N,V,f,R,h⟩ := Clip.rational_shift δ hδ
  let e := Fintype.equivFin V
  exact ⟨N,label R e,(label_soft R e .complex).trans (h .complex).2⟩

theorem UnitGraph.gap_one (U : UnitGraph) : U.graph.v = 1 := by
  rw [Graph.v, Clip.gap, U.values.2.2.2, U.values.2.2.1]
  ring

end BoundaryDomains.Effective
