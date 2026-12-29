import Theoretical.Foundations.GameCoding.ComputablePairs
import Theoretical.Foundations.GameCoding.VertexDecoding
import Theoretical.Foundations.EffectiveGraphs.PartitionRun

/-! # A single finite graph code computed without testing the input predicate -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {H : Games} {e i j a b : ℕ}

theorem PrintedGames.graph (h : PrintedGames H) : Run Zero H.samples.table := by
  refine Run.graph_fin ((h.questions.nmul h.answers).nadd (Run.const 1))
    (h.edge Run.fst Run.snd.left Run.snd.right) ?_
  exact H.edge_at

theorem PrintedGames.uniform (h : PrintedGames H) : Uniform H.samples := by
  exact ⟨h.graph,h.questions.nadd (Run.const 1)⟩

end BoundaryDomains.Effective
