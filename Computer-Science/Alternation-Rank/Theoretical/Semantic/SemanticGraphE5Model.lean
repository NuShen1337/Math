import Theoretical.Semantic.SemanticGraphModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel

/-! Model-level `RankTruncation.Program` definition for E4 (`completionProgram`). -/

namespace NPOracle.SemanticGraph

open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open CertificateVerifier AdaptiveSATBlocks

/-- Explicit `RankTruncation.Program` realizing the minimal monotone completion of `(F, G)`. -/
noncomputable def completionProgram (F : RawSystem) (G : Signs F.q) : RankTruncation.Program where
  q := F.q
  size := F.q + (F.q * F.witnessBits + F.witnessBits)
  graph := G.graph
  output := RawSystem.lastBit
  verify i q' u :=
    let p : History i := fun k => u ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
    let α : Transcript (F.q * F.witnessBits) := fun k =>
      u ⟨F.q + k.val, by have := k.isLt; omega⟩
    let w : Transcript F.witnessBits := fun k =>
      u ⟨F.q + F.q * F.witnessBits + k.val, by have := k.isLt; omega⟩
    @decide (∀ j : Fin i.val, p j = true →
      (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
        (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
          (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true)
      (Classical.propDecidable _) &&
    @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
    (F.verify i).eval (Fin.append p w)

end NPOracle.SemanticGraph
