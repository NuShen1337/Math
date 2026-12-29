import Theoretical.Inverse.PrintLanguage.TestBlocks
import Statement.Inverse.CounterCode.GraphLetters
import Theoretical.Foundations.EffectiveGraphs.EdgeRead

/-! # The edge-test list visits both orientations of every graph edge -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem edge_list (x : Request) (U : Graph) :
    x ∈ pairRows U.n U.edge Request.edge ↔
      ∃ a ∈ arcs U.G, x=.edge a.1.val a.2.val := by
  rw [mem_pairs]
  constructor
  · rintro ⟨i,hi,j,hj,he,rfl⟩
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),mem_filter.mpr ⟨mem_univ _,(Graph.edges hi hj).mp he⟩,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,a.1.isLt,_,a.2.isLt,(Graph.at_fin _ _).mpr (mem_filter.mp ha).2,rfl⟩

theorem graph_membership (x : Request) (U : Graph) :
    graphRows (arcs U.G) x ↔ x ∈ graphTests U ∧ x≠.skip := by
  rw [graphTests,List.mem_append,List.mem_append,mem_shifts,mem_squares,edge_list]
  cases x <;> simp [graphRows,eq_comm]

end BoundaryDomains.Counter
