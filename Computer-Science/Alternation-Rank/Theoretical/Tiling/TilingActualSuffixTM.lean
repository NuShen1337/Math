import Theoretical.Tiling.TilingActualSuffixTMModel
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.GridTiling.TilingActualSuffixTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) :
    RunsIn a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

private def wireTape (last : Bool) (s : Tapes) (word : List Unit) : Tapes :=
  if last then { s with projection := word } else { s with arity := word }

private def remember (last : Bool) (s : Tapes) (n : Nat) : Tapes :=
  if last then s else
    { s with projection := List.replicate n () ++ s.projection, retained := List.replicate n () ++ s.retained }

private def fieldTape (threshold : Bool) (s : Tapes) (word : List Bool) : Tapes :=
  if threshold then { s with threshold := word } else { s with formula := word }

private def afterField (threshold : Bool) (s : Tapes) : Cfg :=
  if threshold then ready .reverse s else ready (.wire true) { s with backward := false :: s.backward }

local macro "suffix_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,ready,configure,jump,emit,wireSlot,readField,fieldSlot,
    wireTape,fieldTape,remember,afterField] <;> congr <;> funext k <;> cases k <;> rfl)

private theorem start_step (s : Tapes) :
    step (ready .start s) = some (ready (.wire false) { s with backward := (unary 1).reverse ++ s.backward }) := by
  simp only [show (unary 1).reverse = [false,true] from rfl, List.cons_append,List.nil_append]
  suffix_step

private theorem wire_step (last : Bool) (word : List Unit) (s : Tapes) :
    step (ready (.wire last) (wireTape last s (() :: word))) =
      some (ready (.wire last) (wireTape last (remember last { s with backward := true :: s.backward } 1) word)) := by
  cases last <;> suffix_step

private theorem wire_end (last : Bool) (s : Tapes) :
    step (ready (.wire last) (wireTape last s [])) =
      some (ready (.field last) (wireTape last { s with backward := false :: s.backward } [])) := by
  cases last <;> suffix_step

private theorem to_back (n : Nat) : (unary n).reverse = false :: List.replicate n true := by
  simp [unary]

private theorem repeat_cons {A : Type} (n : Nat) (a : A) (tail : List A) :
    List.replicate n a ++ a :: tail = a :: (List.replicate n a ++ tail) := by
  rw [← show [a] ++ tail = a :: tail from rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem wire_run (last : Bool) (n : Nat) (s : Tapes) :
    RunsIn (ready (.wire last) (wireTape last s (List.replicate n ())))
      (ready (.field last) (wireTape last (remember last { s with backward := (unary n).reverse ++ s.backward } n) []))
      (n+1) := by
  induction n generalizing s with
  | zero => cases last <;> exact one (wire_end _ s)
  | succ n ih =>
    have step := wire_step last (List.replicate n ()) s
    have rest := ih (remember last { s with backward := true :: s.backward } 1)
    cases last <;> simpa only [remember, Bool.false_eq_true, ite_false, ite_true, List.replicate_succ,
      List.replicate_zero, List.cons_append, List.nil_append, to_back, repeat_cons, Nat.add_comm 1 (n+1)] using
      follow (one step) rest

private theorem field_step (isThreshold b : Bool) (tail : List Bool) (s : Tapes) :
    step (ready (.field isThreshold) (fieldTape isThreshold s (b :: tail))) =
      some (ready (.field isThreshold) (fieldTape isThreshold { s with backward := b :: s.backward } tail)) := by
  cases isThreshold <;> cases b <;> suffix_step

private theorem field_end (isThreshold : Bool) (s : Tapes) :
    step (ready (.field isThreshold) (fieldTape isThreshold s [])) =
      some (afterField isThreshold (fieldTape isThreshold s [])) := by
  cases isThreshold <;> suffix_step

private theorem field_run (isThreshold : Bool) (word : List Bool) (s : Tapes) :
    RunsIn (ready (.field isThreshold) (fieldTape isThreshold s word))
      (afterField isThreshold (fieldTape isThreshold { s with backward := word.reverse ++ s.backward } []))
      (word.length+1) := by
  induction word generalizing s with
  | nil => exact one (field_end isThreshold s)
  | cons b word ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.add_comm 1 (word.length+1)] using
      follow (one (field_step isThreshold b word s)) (ih { s with backward := b :: s.backward })

private theorem reverse_step (b : Bool) (s : Tapes) :
    step (ready .reverse { s with backward := b :: s.backward }) =
      some (ready .reverse { s with output := b :: s.output }) := by
  cases b <;> suffix_step

private theorem reverse_end (s : Tapes) :
    step (ready .reverse { s with backward := [] }) = some (configure none { s with backward := [] }) := by
  suffix_step

private theorem reverse_run (word : List Bool) (s : Tapes) :
    RunsIn (ready .reverse { s with backward := word })
      (configure none { s with backward := [], output := word.reverse ++ s.output }) (word.length+1) := by
  induction word generalizing s with
  | nil => exact one (reverse_end s)
  | cons b word ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.add_comm 1 (word.length+1)] using
      follow (one (reverse_step b { s with backward := word })) (ih { s with output := b :: s.output })

/-- Assemble the last local circuit, the projection output circuit, and the
threshold. The original query count is preserved for the sign planes and
the preceding constant-true locals. -/
theorem run_suffix (q : Nat) (formula threshold : List Bool) :
    Nonempty (EvalsToInTime machine.step (start q formula threshold)
      (some (final q formula threshold)) (timeBound q formula threshold)) := by
  let units := List.replicate q ()
  let front : Tapes := { arity := units, formula := formula, threshold := threshold }
  let p₀ := (unary 1).reverse
  let p₁ := (unary q).reverse ++ p₀
  let p₂ := false :: (formula.reverse ++ p₁)
  let p₃ := (unary q).reverse ++ p₂
  let p₄ := threshold.reverse ++ p₃
  have first := one (start_step front)
  have wire := wire_run false q { front with backward := p₀ }
  have form := field_run false formula { projection := units, retained := units, threshold := threshold, backward := p₁ }
  have proj := wire_run true q { retained := units, threshold := threshold, backward := p₂ }
  have thresh := field_run true threshold { retained := units, backward := p₃ }
  have flush := reverse_run p₄ { retained := units }
  simp only [wireTape, fieldTape, remember, afterField, Bool.false_eq_true, ite_true, ite_false,
    front, units, p₀, p₁, p₂, p₃, p₄, List.append_nil] at first wire form proj thresh flush
  have all := follow first (follow wire (follow form (follow proj (follow thresh flush))))
  have reverseWord : p₄ = (suffix q formula threshold).reverse := by
    simp [p₄,p₃,p₂,p₁,p₀,suffix,List.reverse_append,List.append_assoc,show unary 0 = [false] from rfl]
  have clock : 1+(q+1+(formula.length+1+(q+1+(threshold.length+1+(p₄.length+1))))) =
      timeBound q formula threshold := by
    rw [reverseWord, List.length_reverse]
    simp only [suffix, timeBound, List.length_append, unary_length]
    omega
  change RunsIn (start q formula threshold)
    (configure none { retained := units, output := p₄.reverse })
    (1+(q+1+(formula.length+1+(q+1+(threshold.length+1+(p₄.length+1)))))) at all
  rw [clock, reverseWord, List.reverse_reverse] at all
  exact all

end NPOracle.GridTiling.TilingActualSuffixTM
