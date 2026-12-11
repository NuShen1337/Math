import Theoretical.Rank.RankWitnessPackTMModel

namespace NPOracle.RankWitnessPackTM

open Turing StateTransition

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

local macro "pack_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,config,instructions,jump,Function.update,Option.isSome,Option.getD] <;>
    congr <;> funext k <;> cases k <;> rfl)

private theorem scan_cell (b : Bool) (bits rev out : List Bool) (count : List Unit) :
    step (config (some .scan) (b::bits) rev out count) = some (config (some .scan) bits (b::rev) out (()::count)) := by pack_step

private theorem scan_end (rev out : List Bool) (count : List Unit) :
    step (config (some .scan) [] rev out count) = some (config (some .restore) [] rev out count) := by pack_step

private theorem restore_cell (b : Bool) (rev out : List Bool) (count : List Unit) :
    step (config (some .restore) [] (b::rev) out count) = some (config (some .restore) [] rev (b::out) count) := by pack_step

private theorem restore_end (out : List Bool) (count : List Unit) :
    step (config (some .restore) [] [] out count) = some (config (some .length) [] [] (false::out) count) := by pack_step

private theorem prefix_cell (out : List Bool) (count : List Unit) :
    step (config (some .length) [] [] out (()::count)) = some (config (some .length) [] [] (true::out) count) := by pack_step

private theorem prefix_end (out : List Bool) :
    step (config (some .length) [] [] out []) = some (config none [] [] out []) := by pack_step

private theorem cons_replicate {A : Type} (a : A) (n : Nat) (tail : List A) :
    List.replicate n a++a::tail = List.replicate (n+1) a++tail := by
  rw [List.replicate_succ',List.append_assoc]
  rfl

private theorem scan (bits rev out : List Bool) (count : List Unit) :
    Runs (config (some .scan) bits rev out count)
      (config (some .restore) [] (bits.reverse++rev) out (List.replicate bits.length ()++count)) (bits.length+1) := by
  induction bits generalizing rev count with
  | nil => exact one (scan_end rev out count)
  | cons b bits ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      cons_replicate,Nat.add_comm 1 (bits.length+1)] using follow (one (scan_cell b bits rev out count)) (ih (b::rev) (()::count))

private theorem restore (rev out : List Bool) (count : List Unit) :
    Runs (config (some .restore) [] rev out count) (config (some .length) [] [] (false::(rev.reverse++out)) count)
      (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact one (restore_end out count)
  | cons b rev ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (rev.length+1)] using follow (one (restore_cell b rev out count)) (ih (b::out))

private theorem prefix_run (out : List Bool) (n : Nat) :
    Runs (config (some .length) [] [] out (List.replicate n ()))
      (config none [] [] (List.replicate n true++out) []) (n+1) := by
  induction n generalizing out with
  | zero => exact one (prefix_end out)
  | succ n ih =>
    simpa only [List.replicate_succ,List.cons_append,cons_replicate,Nat.add_comm 1 (n+1)] using
      follow (one (prefix_cell out (List.replicate n ()))) (ih (true::out))

/-- Starting with the witness already on its output tape, prepend the
instance and its unary length. This leaves the standard packed rank input
and clears the work tapes. -/
theorem run_pack (input witness : List Bool) : Nonempty (EvalsToInTime machine.step (start input witness)
    (some (haltList machine (RankVerifierTM.pack input witness))) (timeBound input.length)) := by
  have read := scan input [] witness []
  simp only [List.append_nil] at read
  have put := restore input.reverse witness (List.replicate input.length ())
  have len := prefix_run (false::(input++witness)) input.length
  simp only [List.reverse_reverse,List.length_reverse] at put
  have run := follow (follow read put) len
  have clock (n : Nat) : n+1+(n+1)+(n+1) = timeBound n := by unfold timeBound; omega
  have cfg : config none [] [] (List.replicate input.length true++false::(input++witness)) [] =
      haltList machine (RankVerifierTM.pack input witness) := by
    unfold config haltList
    congr
    funext k
    cases k <;> simp [machine,RankVerifierTM.pack,ThresholdEncoding.unary,List.append_assoc]
    rfl
  rw [clock,cfg] at run
  exact run

end NPOracle.RankWitnessPackTM
