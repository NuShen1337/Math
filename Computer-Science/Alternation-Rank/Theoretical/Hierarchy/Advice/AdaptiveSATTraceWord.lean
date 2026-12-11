import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Machines.SAT.SATFramePayloadTM

namespace NPOracle.AdaptiveSATBlocks

open Turing StateTransition

/-- A repeated execution sees the prefix of its own recorded transcript.
The prefix can be extracted from the contiguous row of raw reply bits. -/
theorem history_is_local_prefix {copies slots : Nat} (trace : Transcript (copies * slots)) (i : Fin (copies * slots)) :
    let pair := finProdFinEquiv.symm i
    List.ofFn (repeatedHistory i (history trace i)) =
      (List.ofFn (repeatedTranscript trace pair.1)).take pair.2.val := by
  let pair := finProdFinEquiv.symm i
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take]
    exact (Nat.min_eq_left pair.2.isLt.le).symm
  · intro j hleft hright
    simp only [List.getElem_ofFn, List.getElem_take]
    apply congrArg trace
    exact Fin.ext rfl

/-- Starting from a single copy's recorded answers, the actual prefix
machine returns the history for that occurrence without reading a later answer. -/
theorem local_history_machine {copies slots : Nat} (trace : Transcript (copies * slots)) (i : Fin (copies * slots)) :
    let pair := finProdFinEquiv.symm i
    let code := List.ofFn (repeatedTranscript trace pair.1)
    let past := List.ofFn (repeatedHistory i (history trace i))
    Nonempty (EvalsToInTime SATFramePayloadTM.machine.step
      (SATFramePayloadTM.config (some .take) code (List.replicate pair.2.val true) [] [])
      (some (SATFramePayloadTM.final (code.drop pair.2.val) past)) (2 * (pair.2.val + 1))) := by
  let pair := finProdFinEquiv.symm i
  let code := List.ofFn (repeatedTranscript trace pair.1)
  let before := code.take pair.2.val
  let after := code.drop pair.2.val
  have len : before.length = pair.2.val := by
    simp only [before, code, List.length_take, List.length_ofFn]
    exact Nat.min_eq_left pair.2.isLt.le
  have whole : before ++ after = code := List.take_append_drop _ _
  have physical := SATFramePayloadTM.run_payload before after
  rw [whole, len] at physical
  rw [history_is_local_prefix]
  exact physical

end NPOracle.AdaptiveSATBlocks
