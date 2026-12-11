import Theoretical.Hierarchy.Advice.RawParityWitnessInputTMModel
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Hierarchy.Advice.RawParityWitnessTM

namespace NPOracle.RawParityWitnessInputTM

open Turing StateTransition ThresholdEncoding

private abbrev RunsIn (a b : Cfg) (steps : Nat) := Nonempty (EvalsToInTime machine.step a (some b) steps)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) : RunsIn a c (p + q) := by
  obtain ⟨st⟩ := h
  obtain ⟨en⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q _ _ _ st en⟩

private theorem arity_bit (word witness rev : List Bool) (count : Nat) :
    machine.step (config (some .arity) false (true :: word) witness rev count) =
      some (config (some .arity) false word witness (true :: rev) (count + 1)) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, jump, List.head?, List.tail]
  conv_lhs => whnf
  congr
  funext k
  cases k <;> rfl

private theorem arity_end (word witness rev : List Bool) (count : Nat) :
    machine.step (config (some .arity) false (false :: word) witness rev count) =
      some (config (some .prefix) false word witness (false :: rev) count) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, jump, List.head?, List.tail]
  conv_lhs => whnf
  congr
  funext k
  cases k <;> rfl

private theorem prefix_bit (word witness rev : List Bool) (count : Nat) (bit : Bool) :
    machine.step (config (some .prefix) false word (bit :: witness) rev (count + 1)) =
      some (config (some .prefix) false word witness (bit :: rev) count) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, jump, List.head?, List.tail, Option.isSome, Option.getD]
  conv_lhs => whnf
  congr
  funext k
  cases k <;> rfl

private theorem prefix_end (word witness rev : List Bool) :
    machine.step (config (some .prefix) false word witness rev 0) =
      some (config (some .body) false word witness rev 0) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, jump]

private theorem body_bit (word witness rev : List Bool) (bit : Bool) :
    machine.step (config (some .body) false (bit :: word) witness rev 0) =
      some (config (some .body) false word witness (bit :: rev) 0) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, jump, List.head?, List.tail, Option.isSome, Option.getD]
  funext k
  cases k <;> rfl

private theorem body_end (witness rev : List Bool) :
    machine.step (config (some .body) false [] witness rev 0) =
      some (config (some .restore) false [] witness rev 0) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, jump, List.head?, List.tail, Option.isSome]
  rfl

private theorem restore_bit (word witness rev : List Bool) (bit : Bool) :
    machine.step (config (some .restore) false word witness (bit :: rev) 0) =
      some (config (some .restore) false (bit :: word) witness rev 0) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, jump, List.head?, List.tail, Option.isSome, Option.getD]
  funext k
  cases k <;> rfl

private theorem restore_end (word witness : List Bool) :
    machine.step (config (some .restore) false word witness [] 0) = some (final word witness) := by
  change TM2.step instructions _ = _
  simp [config, final, TM2.step, instructions, TM2.stepAux, leave, List.head?, List.tail, Option.isSome]
  rfl

private theorem arity_empty (witness rev : List Bool) (count : Nat) :
    machine.step (config (some .arity) false [] witness rev count) = some (config none false [] witness rev count) := by
  change TM2.step instructions _ = _
  simp [config, TM2.step, instructions, TM2.stepAux, leave, List.head?, List.tail]
  conv_lhs => whnf
  congr
  funext k
  cases k <;> rfl

private theorem scan_missing_arity (word witness rev : List Bool) (count : Nat) (h : readUnary word = none) :
    ∃ finish : Cfg, finish.l = none ∧ finish.var.valid = false ∧
      RunsIn (config (some .arity) false word witness rev count) finish (word.length + 1) := by
  induction word generalizing count rev with
  | nil => exact ⟨_, rfl, rfl, one (arity_empty witness rev count)⟩
  | cons bit word ih =>
    cases bit with
    | false => simp [readUnary] at h
    | true =>
      have ht : readUnary word = none := by
        cases hh : readUnary word <;> simp [readUnary, hh] at h ⊢
      obtain ⟨finish, hl, hv, tail⟩ := ih (true :: rev) (count + 1) ht
      refine ⟨finish, hl, hv, ?_⟩
      simpa only [List.length_cons, Nat.add_comm 1] using thenRun (one (arity_bit word witness rev count)) tail

private theorem scan_arity (arity count : Nat) (body witness rev : List Bool) :
    RunsIn (config (some .arity) false (unary arity ++ body) witness rev count)
      (config (some .prefix) false body witness ((unary arity).reverse ++ rev) (count + arity)) (arity + 1) := by
  induction arity generalizing count rev with
  | zero => exact one (arity_end body witness rev count)
  | succ n ih =>
    have h := thenRun (one (arity_bit (unary n ++ body) witness rev count)) (ih (count + 1) (true :: rev))
    have hu : unary (n + 1) = true :: unary n := rfl
    simpa only [hu, List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append,
      Nat.add_assoc, Nat.add_comm 1] using h

private theorem scan_prefix (word assigned tail rev : List Bool) :
    RunsIn (config (some .prefix) false word (assigned ++ tail) rev assigned.length)
      (config (some .body) false word tail (assigned.reverse ++ rev) 0) (assigned.length + 1) := by
  induction assigned generalizing rev with
  | nil => exact one (prefix_end word tail rev)
  | cons b rest ih =>
    have h := thenRun (one (prefix_bit word (rest ++ tail) rev rest.length b)) (ih (b :: rev))
    simpa only [List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1] using h

private theorem scan_body (body tail rev : List Bool) :
    RunsIn (config (some .body) false body tail rev 0)
      (config (some .restore) false [] tail (body.reverse ++ rev) 0) (body.length + 1) := by
  induction body generalizing rev with
  | nil => exact one (body_end tail rev)
  | cons b rest ih =>
    have h := thenRun (one (body_bit rest tail rev b)) (ih (b :: rev))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1] using h

private theorem restore_word (rev word witness : List Bool) :
    RunsIn (config (some .restore) false word witness rev 0) (final (rev.reverse ++ word) witness) (rev.length + 1) := by
  induction rev generalizing word with
  | nil => exact one (restore_end word witness)
  | cons b rest ih =>
    have h := thenRun (one (restore_bit word witness rest b)) (ih (b :: word))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1] using h

/-- A finite two-stack input preparation interleaves the assignment
prefix and keeps all unused witness bits on a separate stack. -/
theorem prepare_word_assignment (arity : Nat) (body assigned tail : List Bool) (hprefix : assigned.length = arity) :
    RunsIn (start (unary arity ++ body) (assigned ++ tail))
      (final (unary arity ++ assigned ++ body) tail) (4 * arity + 2 * body.length + 5) := by
  have ha := scan_arity arity 0 body (assigned ++ tail) []
  simp only [List.append_nil, Nat.zero_add] at ha
  have hp := scan_prefix body assigned tail (unary arity).reverse
  rw [hprefix] at hp
  have hb := scan_body body tail (assigned.reverse ++ (unary arity).reverse)
  have hr := restore_word (body.reverse ++ (assigned.reverse ++ (unary arity).reverse)) [] tail
  have finish := thenRun (thenRun (thenRun ha hp) hb) hr
  simp only [List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse, List.append_nil,
    unary_length, hprefix] at finish
  have hsteps : arity + 1 + (arity + 1) + (body.length + 1) + (body.length + (arity + (arity + 1)) + 1) =
      4 * arity + 2 * body.length + 5 := by omega
  rw [hsteps] at finish
  exact finish

theorem reject_missing_word_arity (word witness : List Bool) (h : readUnary word = none) :
    ∃ finish : Cfg, finish.l = none ∧ finish.var.valid = false ∧ RunsIn (start word witness) finish (word.length + 1) :=
  scan_missing_arity word witness [] 0 h

end NPOracle.RawParityWitnessInputTM
