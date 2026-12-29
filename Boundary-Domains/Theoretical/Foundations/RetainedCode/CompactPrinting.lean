import Theoretical.Foundations.RetainedCode.OldNames
import Theoretical.Foundations.EffectiveGraphs.PartitionRun

/-! # The surviving rows, graph and clique labels are uniformly computable -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem PrintedGames.survive (h : PrintedGames H) : Computes Zero H.survive := by
  have he : Run Zero (fun z : (ℕ × ℕ) × ℕ => z.1.1) := Run.fst.left
  have hx : Run Zero (fun z : (ℕ × ℕ) × ℕ => z.1.2) := Run.fst.right
  exact ((h.rejection he hx hx Run.snd Run.snd).not.ex_lt
    (h.answers.comp Run.fst)).all_lt h.questions

theorem PrintedGames.kept_graph (h : PrintedGames H) : Run Zero H.keptGraph := by
  refine Run.graph_fin (h.before Run.id h.width)
    (h.edge Run.fst (h.restore Run.fst Run.snd.left)
      (h.restore Run.fst Run.snd.right)) ?_
  exact fun _ _ _ => Iff.rfl

theorem PrintedGames.kept_label (h : PrintedGames H) : Run Zero H.keptLabel := by
  exact ((h.restore Run.fst Run.snd).nsub (Run.const 1)).ndiv (h.answers.comp Run.fst)

theorem PrintedGames.listed_uniform (h : PrintedGames H) : Uniform H.listed := by
  exact ⟨h.survive.ite h.kept_graph (Run.const (Graph.clique 2)),
    h.survive.ite h.questions (Run.const 2)⟩

theorem PrintedGames.listed_label (h : PrintedGames H) : Run Zero H.listedLabel := by
  exact (h.survive.comp Run.fst).ite h.kept_label Run.snd

end BoundaryDomains.Effective
