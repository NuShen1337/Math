import Paper.Bounds.Profiles.CloneLaw
import Paper.Foundations.GroupGraphs.UnitExample

/-! # An unconditional increase in the minimum on the face of maximum score -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

theorem strict_face_example :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
      IsLeast ((fun x => soft .complex H.Adj - x.1 + x.2) '' region H.Adj) (gap H.Adj) ∧
      IsLeast ((fun x => soft .complex H.Adj - x.1 + x.2) ''
        {x ∈ region H.Adj | x.1 = soft .complex H.Adj}) (topPrice H.Adj) ∧
      gap H.Adj = 2 ∧ 4 ≤ topPrice H.Adj ∧ gap H.Adj < topPrice H.Adj := by
  obtain ⟨_,W,hW,G,_,_,_,h⟩ := RootTable.unit_example
  have hg : gap G.Adj = 1 := (h .complex).2.2.2.2.1
  let H : SimpleGraph (W × Fin 2) :=
    { Adj := copiesOf G.Adj 2
      symm := ⟨fun x y e => (show G.Adj x.1 y.1 from e).symm⟩
      loopless := ⟨fun x => G.loopless.irrefl x.1⟩ }
  obtain ⟨h₁,h₂,h₃⟩ := clone_law (E := G.Adj) (k := 2) (fun v => G.loopless.irrefl v)
  refine ⟨_,inferInstance,H,(two_losses H.Adj).2.2,top_face_minimum H.Adj,?_,?_,
    h₃ (by rw [hg];norm_num) (by decide)⟩
  · change gap (copiesOf G.Adj 2) = 2
    rw [copies_gap,hg]
    norm_num
  · change 4 ≤ topPrice (copiesOf G.Adj 2)
    rw [h₁]
    rw [hg] at h₂
    push_cast
    linarith

end BoundaryDomains.Bounds.Loss
