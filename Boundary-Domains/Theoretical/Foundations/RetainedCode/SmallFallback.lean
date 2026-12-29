import Statement.Foundations.RetainedCode.ListedGraphs
import Theoretical.Foundations.GameCoding.PartitionBound
import Theoretical.Foundations.Clipping.UnionWindows

/-! # Both choices of partition of the exceptional graph -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Graph.fallback_cap (F : Coeff) :
    soft F (Graph.clique 2).G.Adj ≤ 1 := by
  have h : HasPartition (Graph.clique 2).G 1 := by
    refine ⟨fun _ => 0,fun y => ⟨⟨0,show 0 < 2 from by decide⟩,Subsingleton.elim _ _⟩,fun u v hn _ => ?_⟩
    exact hn
  simpa only [Nat.cast_one] using h.soft_le F

theorem Graph.fallback_partition : HasPartition (Graph.clique 2).G 2 := by
  exact ⟨id,Function.surjective_id,fun _ _ he h => (he h).elim⟩

end BoundaryDomains.Effective
