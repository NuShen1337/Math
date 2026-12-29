import Statement.Inverse.NumberedMinimum.MinimumPrinter
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # The printed edge signs and the disjoint-union numbering -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Short Compiler Compiler.SharpCode
open scoped Classical

variable {V J : Type} {A B : Diagram} {d n : ℕ} {z : ℝ}

theorem pairedRows_eq (A B : Diagram) :
    pairedRows A B = Minimum.meetList A.G.Adj B.G.Adj := by
  funext i
  rcases i with i|⟨u,v⟩|⟨u,v⟩
  · rfl
  · simp [pairedRows,Minimum.meetList,Minimum.paired,Minimum.twoEdges,Minimum.fiber]
    congr 1
  · simp [pairedRows,Minimum.meetList,Minimum.paired,Minimum.twoEdges,Minimum.along,Minimum.fiber]
    congr 1

theorem relabel_value [Fintype V] [Fintype J] {G : SimpleGraph V} {H : SimpleGraph J}
    (e : G ≃g H) (F : Coeff) (d : ℕ) (z : ℝ) :
    optimum F G.Adj d z = optimum F H.Adj d z := by
  have a := Effective.iso_scores (G := G) (H := H) e.toEquiv
    (fun _ _ => e.map_rel_iff.symm) F d z
  have b := Effective.iso_scores (G := H) (H := G) e.symm.toEquiv
    (fun _ _ => e.symm.map_rel_iff.symm) F d z
  exact congrArg sSup (Set.Subset.antisymm a b)

theorem addPoints_value (A : Diagram) (n : ℕ) (F : Coeff) (d : ℕ) (z : ℝ) :
    optimum F (A.addPoints n).G.Adj d z =
      optimum F (A.G ⊕g (⊥ : SimpleGraph (Fin n))).Adj d z := by
  let := sumRel A.G (⊥ : SimpleGraph (Fin n))
  exact relabel_value (graphIso (A.G ⊕g (⊥ : SimpleGraph (Fin n))) finSumFinEquiv) F d z

end BoundaryDomains.CodeGraph
