import Theoretical.Inverse.GraphWords.EdgeRows
import Theoretical.Inverse.PrintLanguage.PhraseTrace

/-! # Decoding an arbitrary graph emitted by the printer -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem encode_graph (U : Graph) : encodes (graphWord U) U.n (graphRows (arcs U.G)) := by
  exact encodes_all _ _ (fun x => graph_membership x U)

theorem graph_spelling {f : ℕ → Mark} {T D : ℕ → ℕ} {L : ℕ → Graph}
    (h : Typed f T D (fun i => graphWord (L i))) (hs : ∀ i, 0 < (L i).n) :
    GraphPrint f T L := by
  exact ⟨h.valid,hs,fun i => h.spelling i (encode_graph _)⟩

end BoundaryDomains.Counter
