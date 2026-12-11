import Theoretical.Machines.Core.QueryTemplateTMModel

namespace NPOracle.QueryTemplateTM

open Turing StateTransition

private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem runs_then {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) : RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q a b (some c) h k⟩

local macro "template_step" : tactic =>
  `(tactic| simp [machine, TM2.step, TM2.stepAux, instructions, config, jump, stop, fixedValue, Function.update] <;> congr <;>
    funext k <;> cases k <;> rfl)

private theorem fixed_step (p : List Piece) (bits word out : List Bool) (b : Bool) :
    machine.step (config (some .read) false (.fixed b :: p) bits word out) =
      some (config (some .read) false p bits (b :: word) out) := by template_step

private theorem consume_step (p : List Piece) (bits word out : List Bool) (b : Bool) :
    machine.step (config (some .read) false (.nextBit :: p) (b :: bits) word out) =
      some (config (some .read) false p bits (b :: word) out) := by template_step

private theorem finish_step (word out : List Bool) :
    machine.step (config (some .read) false [] [] word out) =
      some (config (some .finish) false [] [] word out) := by template_step

private theorem reverse_step (word out : List Bool) (b : Bool) :
    machine.step (config (some .finish) false [] [] (b :: word) out) =
      some (config (some .finish) false [] [] word (b :: out)) := by template_step

private theorem last_step (out : List Bool) :
    machine.step (config (some .finish) false [] [] [] out) = some (final out) := by
  unfold final
  template_step

private theorem fill_run (p : List Piece) (bits scratch out word : List Bool) (h : fill p bits = some word) :
    RunsIn (config (some .read) false p bits scratch out)
      (config (some .finish) false [] [] (word.reverse ++ scratch) out) (p.length + 1) := by
  induction p generalizing bits scratch word with
  | nil =>
    cases bits with
    | nil =>
      have hw : word = [] := by simpa [fill, eq_comm] using h
      subst word
      exact one (finish_step scratch out)
    | cons _ _ => simp [fill] at h
  | cons piece tail ih =>
    have hnext (b : Bool) (bs : List Bool) (stepFirst : machine.step (config (some .read) false
        (piece :: tail) bits scratch out) = some (config (some .read) false tail bs (b :: scratch) out))
        (hfill : (fill tail bs).map (b :: ·) = some word) :
        RunsIn (config (some .read) false (piece :: tail) bits scratch out)
          (config (some .finish) false [] [] (word.reverse ++ scratch) out) ((piece :: tail).length + 1) := by
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hfill
      simpa only [List.length_cons, Nat.add_comm 1 (tail.length + 1), List.reverse_cons,
        List.append_assoc, List.singleton_append] using runs_then (one stepFirst) (ih bs (b :: scratch) rest hrest)
    cases piece with
    | fixed b => exact hnext b bits (fixed_step tail bits scratch out b) h
    | nextBit =>
      cases bits with
      | nil => simp [fill] at h
      | cons b bits => exact hnext b bits (consume_step tail bits scratch out b) h

private theorem reverse_run (scratch out : List Bool) :
    RunsIn (config (some .finish) false [] [] scratch out) (final (scratch.reverse ++ out)) (scratch.length + 1) := by
  induction scratch generalizing out with
  | nil => exact one (last_step out)
  | cons b tail ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (tail.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using runs_then (one (reverse_step tail out b)) (ih (b :: out))

theorem fill_length (p : List Piece) (bits word : List Bool) (h : fill p bits = some word) : word.length = p.length := by
  induction p generalizing bits word with
  | nil => cases bits <;> simp_all [fill]
  | cons piece tail ih =>
    cases piece <;> cases bits <;> simp_all [fill, Option.map_eq_some_iff]
    all_goals
      obtain ⟨rest, hr, rfl⟩ := h
      rw [List.length_cons, ih _ _ hr]

/-- On a well-supplied template, the actual finite TM₂ writes the filled
word and halts after at most two transitions per template token and two
boundary transitions. -/
theorem run_fill (p : List Piece) (bits word : List Bool) (h : fill p bits = some word) :
    RunsIn (start p bits) (final word) (2 * p.length + 2) := by
  have a := fill_run p bits [] [] word h
  have b := reverse_run word.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, fill_length p bits word h] at a b
  have hr := runs_then a b
  simpa [start, show p.length + 1 + (p.length + 1) = 2 * p.length + 2 by omega] using hr

end NPOracle.QueryTemplateTM
