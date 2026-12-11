import Theoretical.Machines.Core.UnaryParserTMModel
import Theoretical.Rank.RankParserWork

namespace NPOracle.ThresholdEncoding

open Turing StateTransition

private theorem parser_step_nil (token : Option Bool) (count : List Bool) :
    unaryParserTM.step (unaryParserConfig (some ()) token [] count) =
      some (unaryParserConfig none none [] count) := by
  simp [unaryParserTM, unaryParserConfig, FinTM2.step, TM2.step, TM2.stepAux]
  congr
  funext k
  cases k <;> rfl

private theorem parser_step_delimiter (token : Option Bool) (rest count : List Bool) :
    unaryParserTM.step (unaryParserConfig (some ()) token (false :: rest) count) =
      some (unaryParserConfig none (some false) rest count) := by
  simp [unaryParserTM, unaryParserConfig, FinTM2.step, TM2.step, TM2.stepAux]
  congr
  funext k
  cases k <;> rfl

private theorem parser_step_true (token : Option Bool) (rest count : List Bool) :
    unaryParserTM.step (unaryParserConfig (some ()) token (true :: rest) count) =
      some (unaryParserConfig (some ()) (some true) rest (true :: count)) := by
  simp [unaryParserTM, unaryParserConfig, FinTM2.step, TM2.step, TM2.stepAux]
  congr
  funext k
  cases k <;> rfl

private def one_step {C : Type} {step : C → Option C} {a b : C} (h : step a = some b) :
    EvalsToInTime step a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

theorem unary_parser_run (bits : List Bool) (already : Nat) (token : Option Bool) :
    Nonempty (EvalsToInTime unaryParserTM.step
      (unaryParserConfig (some ()) token bits (List.replicate already true))
      (some (unaryParserFinal bits already)) ((readUnaryWithWork bits).2 + 1)) := by
  induction bits generalizing already token with
  | nil =>
    exact ⟨one_step (parser_step_nil token _)⟩
  | cons bit tail ih =>
    cases bit with
    | false =>
      have h := one_step (parser_step_delimiter token tail (List.replicate already true))
      exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (Nat.le_add_left _ _)⟩⟩
    | true =>
      have hfirst := one_step (parser_step_true token tail (List.replicate already true))
      have hcount : true :: List.replicate already true = List.replicate (already + 1) true := by
        rw [List.replicate_succ]
      rw [hcount] at hfirst
      have hfinal : unaryParserFinal tail (already + 1) = unaryParserFinal (true :: tail) already := by
        cases h : readUnary tail with
        | none =>
          have hlen : already + 1 + tail.length = already + (true :: tail).length := by simp; omega
          simp [unaryParserFinal, readUnary, h, hlen]
        | some out =>
          obtain ⟨n, suffix⟩ := out
          have hlen : already + 1 + n = already + (n + 1) := by omega
          simp [unaryParserFinal, readUnary, h, hlen]
      obtain ⟨hrest⟩ := ih (already + 1) (some true)
      rw [hfinal] at hrest
      have hrun := hfirst.trans unaryParserTM.step 1 _ _ _ _ hrest
      exact ⟨⟨hrun.toEvalsTo, by simpa [readUnaryWithWork] using hrun.steps_le_m⟩⟩

theorem unary_parser_from_input (bits : List Bool) :
    Nonempty (EvalsToInTime unaryParserTM.step (initList unaryParserTM bits)
      (some (unaryParserFinal bits 0)) ((readUnaryWithWork bits).2 + 1)) := by
  have hinit : initList unaryParserTM bits = unaryParserConfig (some ()) none bits [] := by
    unfold initList unaryParserConfig
    congr
    funext k
    cases k <;> rfl
  rw [hinit]
  exact unary_parser_run bits 0 none

theorem unary_parser_finishes (bits : List Bool) :
    Nonempty (EvalsToInTime unaryParserTM.step (initList unaryParserTM bits)
      (some (unaryParserFinal bits 0)) (bits.length + 1)) ∧
    unaryParserTM.step (unaryParserFinal bits 0) = none ∧
    unaryParserResult (unaryParserFinal bits 0) = readUnary bits := by
  obtain ⟨h⟩ := unary_parser_from_input bits
  have hc := (Nat.le_add_right _ _).trans (unary_parser_work bits).2.le
  refine ⟨⟨⟨h.toEvalsTo, h.steps_le_m.trans (Nat.succ_le_succ hc)⟩⟩, ?_, ?_⟩
  · cases hr : readUnary bits with
    | none => rw [unaryParserFinal, hr]; rfl
    | some answer =>
      obtain ⟨n, rest⟩ := answer
      rw [unaryParserFinal, hr]
      rfl
  · cases hr : readUnary bits with
    | none => simp [unaryParserFinal, unaryParserResult, unaryParserConfig, hr]
    | some answer =>
      obtain ⟨n, rest⟩ := answer
      simp [unaryParserFinal, unaryParserResult, unaryParserConfig, hr]
      change ((List.replicate n true).length, rest) = (n, rest)
      rw [List.length_replicate]

private theorem bitLookup_zero (bits : List Bool) (token : Option Bool) :
    bitLookupTM.step (unaryParserConfig (some ()) token bits []) =
      some (bitLookupFinal bits 0) := by
  simp [bitLookupTM, bitLookupFinal, unaryParserTM, unaryParserConfig, FinTM2.step, TM2.step, TM2.stepAux,
    List.head?_eq_getElem?]
  congr
  funext k
  cases k <;> rfl

private theorem bitLookup_pop (bits count : List Bool) (token : Option Bool) :
    bitLookupTM.step (unaryParserConfig (some ()) token bits (true :: count)) =
      some (unaryParserConfig (some ()) (some true) bits.tail count) := by
  simp [bitLookupTM, unaryParserTM, unaryParserConfig, FinTM2.step, TM2.step, TM2.stepAux]
  congr
  funext k
  cases k <;> rfl

theorem bit_lookup_run (bits : List Bool) (index : Nat) (token : Option Bool) :
    Nonempty (EvalsToInTime bitLookupTM.step
      (unaryParserConfig (some ()) token bits (List.replicate index true))
      (some (bitLookupFinal bits index)) (index + 1)) := by
  induction index generalizing bits token with
  | zero => exact ⟨one_step (bitLookup_zero bits token)⟩
  | succ n ih =>
    have hfirst := one_step (bitLookup_pop bits (List.replicate n true) token)
    have hfinal : bitLookupFinal bits.tail n = bitLookupFinal bits (n + 1) := by
      cases bits <;> simp [bitLookupFinal, List.getElem?_cons_succ, List.drop_succ_cons] <;> rfl
    obtain ⟨hrest⟩ := ih bits.tail (some true)
    rw [hfinal] at hrest
    simpa only [List.replicate_succ] using
      (show Nonempty (EvalsToInTime bitLookupTM.step
        (unaryParserConfig (some ()) token bits (true :: List.replicate n true))
        (some (bitLookupFinal bits (n + 1))) (n + 1 + 1)) from
        ⟨EvalsToInTime.trans bitLookupTM.step 1 _ _ _ _ hfirst hrest⟩)

end NPOracle.ThresholdEncoding
