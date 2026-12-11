import Theoretical.Machines.BitOracle.BitOracleReplayStep

namespace NPOracle.BitOracleReplayTM

open Turing StateTransition BitOracleTime BitOracleReplay ThresholdEncoding SATQueryCertificate

variable (M : Machine) (mode : Bool)

theorem init_eq (bits : List Bool) :
    initList (machine M mode) bits = ready M .header bits 0 [] := by
  refine congrArg (TM2.Cfg.mk (some (Label.header : Label M.base.Λ)) (M.base.initialState,none)) ?_
  funext k
  rcases k with (k|k)
  · rfl
  · cases k <;> rfl

local macro "parse_step" : tactic =>
  `(tactic| simp [machine,FinTM2.step,TM2.step,TM2.stepAux,instructions,config,ready,pop,jump,clean,bank,bit,List.replicate_succ] <;>
      congr 2 <;> funext k <;> rcases k with (k|k) <;> first | rfl | cases k <;> rfl)

theorem header_run (n m : Nat) (tail : List Bool) :
    RunsIn M mode (ready M .header (List.replicate n true ++ tail) m [])
      (ready M .header tail (m+n) []) n := by
  induction n generalizing m with
  | zero => exact refl M mode _
  | succ n ih =>
    have step : (machine M mode).step (ready M .header (true :: (List.replicate n true ++ tail)) m []) =
        some (ready M .header (List.replicate n true ++ tail) (m+1) []) := by parse_step
    rw [List.replicate_succ,List.cons_append,show m+(n+1) = m+1+n by omega,Nat.add_comm n 1]
    exact follow M mode (one M mode step) (ih _)

theorem read_header (n : Nat) (tail : List Bool) :
    RunsIn M mode (initList (machine M mode) (unary n ++ tail)) (ready M .read tail n []) (n+1) := by
  have step : (machine M mode).step (ready M .header (false::tail) n []) =
      some (ready M .read tail n []) := by parse_step
  have h := header_run M mode n 0 (false::tail)
  rw [Nat.zero_add] at h
  rw [init_eq,unary,List.append_assoc]
  exact follow M mode h (one M mode step)

theorem read_body (body rest rev : List Bool) (extra : Nat) :
    RunsIn M mode (ready M .read (body ++ rest) (body.length + extra) rev)
      (ready M .read rest extra (body.reverse ++ rev)) body.length := by
  induction body generalizing rev with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.zero_add,List.reverse_nil]
    exact refl M mode _
  | cons b body ih =>
    have step : (machine M mode).step (ready M .read (b :: (body ++ rest)) (body.length + extra + 1) rev) =
        some (ready M .read (body ++ rest) (body.length + extra) (b :: rev)) := by
      change TM2.step (instructions M mode) _ = _
      simp [TM2.step,TM2.stepAux,instructions,config,ready,pop,jump,clean,bank,bit,List.replicate_succ,Function.update]
      funext k
      rcases k with (k|k) <;> first | rfl | cases k <;> rfl
    simp only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    rw [show body.length + 1 + extra = body.length + extra + 1 by omega,Nat.add_comm body.length 1]
    exact follow M mode (one M mode step) (ih _)

def restore (bits rev answers : List Bool) : Cfg M :=
  config M (some .restore) M.base.initialState (initial M bits).stk answers [] rev []

private theorem to_restore (rest rev : List Bool) :
    (machine M mode).step (ready M .read rest 0 rev) = some (restore M [] rev rest) := by
  change TM2.step (instructions M mode) _ = _
  simp [TM2.step,TM2.stepAux,instructions,config,ready,pop,jump,clean,bank,restore]
  funext k
  rcases k with (k|k)
  · exact (BitMachineCompose.init_empty M.base k).symm
  · cases k <;> rfl

private theorem write_bit (b : Bool) (bits rev answers : List Bool) :
    (machine M mode).step (restore M bits (b::rev) answers) = some (restore M (b::bits) rev answers) := by
  change TM2.step (instructions M mode) _ = _
  simp [TM2.step,TM2.stepAux,instructions,config,pop,jump,clean,bank,restore,bit,initial,
    BitMachineCompose.init_at]
  funext k
  rcases k with (k|k)
  · by_cases h : k = M.base.k₀
    · subst k; simp [bank,BitMachineCompose.init_at]
    · simp [Function.update, bank, h, BitMachineCompose.init_else _ _ h]
  · cases k <;> rfl

private theorem restore_run (rev bits answers : List Bool) :
    RunsIn M mode (restore M bits rev answers)
      (playing M (initial M (rev.reverse ++ bits)) answers) (rev.length + 1) := by
  induction rev generalizing bits with
  | nil =>
    rw [List.reverse_nil,List.nil_append]
    apply one
    unfold restore playing
    parse_step
  | cons b rev ih =>
    have run := follow M mode (one M mode (write_bit M mode b bits rev answers)) (ih (b::bits))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1 (rev.length+1)] using run

/-- The whole framed input is consumed. The body is restored in the
machine's own input alphabet before the first simulated instruction. -/
theorem run_frame (input answers : List Bool) :
    RunsIn M mode (initList (machine M mode) (frame input answers))
      (playing M (replay M input answers) []) (lead (frame input answers).length) := by
  have a := read_header M mode input.length (input ++ answers)
  have b := read_body M mode input answers [] 0
  rw [Nat.add_zero,List.append_nil] at b
  have start := follow M mode (follow M mode a b) (one M mode (to_restore M mode answers input.reverse))
  have c := restore_run M mode input.reverse [] answers
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at c
  have run := follow M mode (follow M mode start c) (play_all M mode (initial M input) answers)
  rw [← List.append_assoc] at run
  refine widen M mode run ?_
  simp only [lead,frame,unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

def rejected (n : Nat) (rev : List Bool) : Cfg M :=
  config M none M.base.initialState (fun _ => []) [] (List.replicate n true) rev []

theorem no_separator (n : Nat) : RunsIn M mode (initList (machine M mode) (List.replicate n true : List Bool))
    (rejected M n []) (n+1) := by
  have h := header_run M mode n 0 []
  rw [Nat.zero_add,List.append_nil] at h
  rw [init_eq]
  apply follow M mode h
  apply one
  unfold rejected
  parse_step

theorem truncated (body : List Bool) (extra : Nat) :
    RunsIn M mode (initList (machine M mode) (unary (body.length + (extra+1)) ++ body))
      (rejected M extra body.reverse) (body.length + (extra+1) + 1 + body.length + 1) := by
  have a := read_header M mode (body.length + (extra+1)) body
  have b := read_body M mode body [] [] (extra+1)
  rw [List.append_nil,List.append_nil] at b
  apply follow M mode (follow M mode a b)
  apply one
  unfold rejected
  change TM2.step (instructions M mode) _ = _
  simp [TM2.step,TM2.stepAux,instructions,config,ready,pop,jump,clean,bank,bit,List.replicate_succ,Function.update]
  funext k
  rcases k with (k|k) <;> first | rfl | cases k <;> rfl

end NPOracle.BitOracleReplayTM
