import Theoretical.Machines.SAT.SATFramePayloadTMModel

namespace NPOracle.SATFramePayloadTM

open Turing StateTransition

private abbrev RunsIn (a b : Cfg) (n : Nat) :=
  Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (he : machine.step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, he⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {m n : Nat}
    (first : RunsIn a b m) (next : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := first
  obtain ⟨next⟩ := next
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

local macro "payload_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, config, instructions, jump, TM2.step, TM2.stepAux, Function.update] <;>
    congr 2 <;> funext k <;> cases k <;> rfl)

private theorem take_bit (bit : Bool) (remaining count reversed : List Bool) :
    machine.step (config (some .take) (bit :: remaining) (true :: count) reversed []) =
      some (config (some .take) remaining count (bit :: reversed) []) := by
  payload_step

private theorem take_last (suffix reversed : List Bool) :
    machine.step (config (some .take) suffix [] reversed []) =
      some (config (some .restore) suffix [] reversed []) := by
  payload_step

private theorem restore_bit (bit : Bool) (suffix reversed payload : List Bool) :
    machine.step (config (some .restore) suffix [] (bit :: reversed) payload) =
      some (config (some .restore) suffix [] reversed (bit :: payload)) := by
  payload_step

private theorem restore_last (suffix payload : List Bool) :
    machine.step (config (some .restore) suffix [] [] payload) = some (final suffix payload) := by
  unfold final
  payload_step

private theorem run_take (payload suffix reversed : List Bool) :
    RunsIn (config (some .take) (payload ++ suffix) (List.replicate payload.length true) reversed [])
      (config (some .restore) suffix [] (payload.reverse ++ reversed) []) (payload.length + 1) := by
  induction payload generalizing reversed with
  | nil => exact one (take_last suffix reversed)
  | cons bit rest ih =>
    have run := thenRun (one (take_bit bit (rest ++ suffix) (List.replicate rest.length true) reversed))
      (ih (bit :: reversed))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append, List.length_cons, List.cons_append,
      List.replicate_succ, Nat.add_comm 1 (rest.length + 1)] using run

/-- Reverse the supplied scratch stack into the output stack, one bit per
step. This also permits the dispatcher to return replies in query order. -/
theorem run_restore (suffix reversed payload : List Bool) :
    RunsIn (config (some .restore) suffix [] reversed payload) (final suffix (reversed.reverse ++ payload))
      (reversed.length + 1) := by
  induction reversed generalizing payload with
  | nil => exact one (restore_last suffix payload)
  | cons bit rest ih =>
    have run := thenRun (one (restore_bit bit suffix rest payload)) (ih (bit :: payload))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rest.length + 1)] using run

theorem run_payload (payload suffix : List Bool) :
    RunsIn (config (some .take) (payload ++ suffix) (List.replicate payload.length true) [] [])
      (final suffix payload) (2 * (payload.length + 1)) := by
  have extract := run_take payload suffix []
  have restore := run_restore suffix payload.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at extract restore
  rw [two_mul]
  exact thenRun extract restore

end NPOracle.SATFramePayloadTM
