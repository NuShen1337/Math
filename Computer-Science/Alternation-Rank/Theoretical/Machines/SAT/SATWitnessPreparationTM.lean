import Theoretical.Machines.SAT.SATWitnessPreparationTMModel
import Theoretical.Machines.SAT.SATQueryCertificate

namespace NPOracle.SATWitnessPreparationTM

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
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) :
    RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

local macro "prep_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,ready,config,jump,emit,reject,Function.update] <;>
    congr <;> funext k <;> cases k <;> rfl)

private theorem repeat_cons {A : Type} (n : Nat) (a : A) (tail : List A) :
    List.replicate n a ++ a :: tail = a :: (List.replicate n a ++ tail) := by
  rw [← show [a] ++ tail = a :: tail from rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem unary_back (n : Nat) : (unary n).reverse = false :: List.replicate n true := by
  simp [unary]

private theorem width_next (s : Tapes) :
    step (ready .width { s with query := true :: s.query }) =
      some (ready .width { s with
        remaining := () :: s.remaining
        wire := () :: s.wire
        backward := true :: s.backward }) := by prep_step

private theorem width_done (s : Tapes) :
    step (ready .width { s with query := false :: s.query }) =
      some (ready .witness { s with backward := false :: s.backward }) := by prep_step

private theorem width_run (n : Nat) (s : Tapes) :
    RunsIn (ready .width { s with query := unary n ++ s.query })
      (ready .witness { s with
        remaining := List.replicate n () ++ s.remaining
        wire := List.replicate n () ++ s.wire
        backward := (unary n).reverse ++ s.backward }) (n+1) := by
  induction n generalizing s with
  | zero => exact one (width_done s)
  | succ n ih =>
    have next := one (width_next { s with query := unary n ++ s.query })
    have rest := ih { s with remaining := () :: s.remaining, wire := () :: s.wire, backward := true :: s.backward }
    have input : unary (n+1) = true :: unary n := by simp [unary,List.replicate_succ]
    simpa only [input,unary_back,List.replicate_succ,List.cons_append,repeat_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append,Nat.add_comm 1 (n+1)]
      using follow next rest

private theorem witness_bit (b : Bool) (s : Tapes) :
    step (ready .witness { s with remaining := () :: s.remaining, witness := b :: s.witness }) =
      some (ready .witness { s with backward := b :: s.backward }) := by
  cases b <;> prep_step

private theorem witness_done (s : Tapes) :
    step (ready .witness { s with remaining := [], witness := [] }) =
      some (ready .wire { s with remaining := [], witness := [], backward := false :: true :: s.backward }) := by
  prep_step

private theorem witness_run (word : List Bool) (s : Tapes) :
    RunsIn (ready .witness { s with remaining := List.replicate word.length (), witness := word })
      (ready .wire { s with remaining := [], witness := [], backward := ((unary 1).reverse ++ word.reverse) ++ s.backward })
      (word.length+1) := by
  induction word generalizing s with
  | nil => exact one (witness_done s)
  | cons b word ih =>
    simpa only [List.length_cons,List.replicate_succ,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.add_comm 1 (word.length+1)] using follow
      (one (witness_bit b { s with remaining := List.replicate word.length (), witness := word }))
      (ih { s with backward := b :: s.backward })

private theorem witness_missing (s : Tapes) :
    step (ready .witness { s with remaining := () :: s.remaining, witness := [] }) =
      some (config none {} { s with witness := [] }) := by prep_step

private theorem witness_extra (b : Bool) (s : Tapes) :
    step (ready .witness { s with remaining := [], witness := b :: s.witness }) =
      some (config none {} { s with remaining := [], witness := b :: s.witness }) := by
  cases b <;> prep_step

private theorem witness_mismatch (n : Nat) (word : List Bool) (s : Tapes) (h : word.length ≠ n) :
    ∃ c, RunsIn (ready .witness { s with remaining := List.replicate n (), witness := word }) c (n+1) ∧
      c.l = none ∧ c.var.valid = false := by
  induction n generalizing word s with
  | zero =>
    cases word with
    | nil => exact False.elim (h rfl)
    | cons b rest => exact ⟨_,one (witness_extra b { s with witness := rest }),rfl,rfl⟩
  | succ n ih =>
    cases word with
    | nil =>
      have bad := one (witness_missing { s with remaining := List.replicate n () })
      exact ⟨_,widen bad (by omega),rfl,rfl⟩
    | cons b word =>
      have next := one (witness_bit b { s with remaining := List.replicate n (), witness := word })
      obtain ⟨c,run,stop,rejected⟩ := ih word { s with backward := b :: s.backward } (by simpa using h)
      exact ⟨c,by simpa only [List.replicate_succ,Nat.add_comm 1 (n+1)] using follow next run,stop,rejected⟩

private theorem wire_bit (s : Tapes) :
    step (ready .wire { s with wire := () :: s.wire }) =
      some (ready .wire { s with backward := true :: s.backward }) := by prep_step

private theorem wire_done (s : Tapes) :
    step (ready .wire { s with wire := [] }) =
      some (ready .formula { s with wire := [], backward := false :: s.backward }) := by prep_step

private theorem wire_run (n : Nat) (s : Tapes) :
    RunsIn (ready .wire { s with wire := List.replicate n () })
      (ready .formula { s with wire := [], backward := (unary n).reverse ++ s.backward }) (n+1) := by
  induction n generalizing s with
  | zero => exact one (wire_done s)
  | succ n ih =>
    simpa only [unary_back,List.replicate_succ,List.cons_append,repeat_cons,Nat.add_comm 1 (n+1)] using
      follow (one (wire_bit { s with wire := List.replicate n () })) (ih { s with backward := true :: s.backward })

private theorem formula_bit (b : Bool) (s : Tapes) :
    step (ready .formula { s with query := b :: s.query }) =
      some (ready .formula { s with backward := b :: s.backward }) := by
  cases b <;> prep_step

private theorem formula_end (s : Tapes) :
    step (ready .formula { s with query := [] }) =
      some (ready .reverse { s with query := [] }) := by prep_step

private theorem formula_run (word : List Bool) (s : Tapes) :
    RunsIn (ready .formula { s with query := word })
      (ready .reverse { s with query := [], backward := word.reverse ++ s.backward }) (word.length+1) := by
  induction word generalizing s with
  | nil => exact one (formula_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1 (word.length+1)] using
      follow (one (formula_bit b { s with query := word })) (ih { s with backward := b :: s.backward })

private theorem flush_bit (b : Bool) (s : Tapes) :
    step (ready .reverse { s with backward := b :: s.backward }) =
      some (ready .reverse { s with output := b :: s.output }) := by
  cases b <;> prep_step

private theorem flush_end (s : Tapes) :
    step (ready .reverse { s with backward := [] }) = some (config none { valid := true } { s with backward := [] }) := by
  prep_step

private theorem flush_run (word : List Bool) (s : Tapes) :
    RunsIn (ready .reverse { s with backward := word })
      (config none { valid := true } { s with backward := [], output := word.reverse ++ s.output }) (word.length+1) := by
  induction word generalizing s with
  | nil => exact one (flush_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1 (word.length+1)] using
      follow (one (flush_bit b { s with backward := word })) (ih { s with output := b :: s.output })

/-- A valid assignment is copied with the original formula. The machine
adds the count and wire index for a single output gate. -/
theorem run_preparation (n : Nat) (formula witness : List Bool) (size : witness.length = n) :
    Nonempty (EvalsToInTime machine.step (start (unary n ++ formula) witness)
      (some (final (assembled n witness formula))) (preparationClock n formula.length)) := by
  let p₀ := (unary n).reverse
  let p₁ := (unary 1).reverse ++ (witness.reverse ++ p₀)
  let p₂ := (unary n).reverse ++ p₁
  let p₃ := formula.reverse ++ p₂
  have front := width_run n { query := formula, witness := witness }
  have proof := witness_run witness { query := formula, wire := List.replicate n (), backward := p₀ }
  have wire := wire_run n { query := formula, backward := p₁ }
  have finishFormula := formula_run formula { backward := p₂ }
  have flush := flush_run p₃ {}
  simp only [List.append_nil] at front flush
  rw [size,List.append_assoc] at proof
  have all := follow front (follow proof (follow wire (follow finishFormula flush)))
  have reversed : p₃ = (assembled n witness formula).reverse := by
    simp only [p₀,p₁,p₂,p₃,assembled,List.reverse_append,List.append_assoc]
  have clock : n+1+(n+1+(n+1+(formula.length+1+(p₃.length+1)))) = preparationClock n formula.length := by
    rw [reversed,List.length_reverse]
    simp only [assembled,unary_length,List.length_append,size,preparationClock]
    omega
  rw [clock,reversed,List.reverse_reverse] at all
  exact all

theorem run_wrong_width (n : Nat) (formula witness : List Bool) (size : witness.length ≠ n) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start (unary n ++ formula) witness) (some c) (2*n+2)) ∧
      c.l = none ∧ c.var.valid = false := by
  have front := width_run n { query := formula, witness := witness }
  simp only [List.append_nil] at front
  obtain ⟨c,fail,stop,rejected⟩ := witness_mismatch n witness
    { query := formula, wire := List.replicate n (), backward := (unary n).reverse } size
  exact ⟨c,widen (follow front fail) (by omega),stop,rejected⟩

private theorem width_missing (s : Tapes) :
    step (ready .width { s with query := [] }) = some (config none {} { s with query := [] }) := by
  prep_step

private theorem missing_width (word : List Bool) (s : Tapes) (bad : readUnary word = none) :
    ∃ c, RunsIn (ready .width { s with query := word }) c (word.length+1) ∧
      c.l = none ∧ c.var.valid = false := by
  induction word generalizing s with
  | nil => exact ⟨_,one (width_missing s),rfl,rfl⟩
  | cons b word ih =>
    cases b with
    | false => cases bad
    | true =>
      have no : readUnary word = none := by
        cases h : readUnary word with
        | none => rfl
        | some pair => simp [readUnary,h] at bad
      have first := one (width_next { s with query := word })
      obtain ⟨c,run,halt,reject⟩ := ih { s with
        remaining := () :: s.remaining
        wire := () :: s.wire
        backward := true :: s.backward } no
      exact ⟨c,by simpa only [List.length_cons,Nat.add_comm 1 (word.length+1)] using follow first run,halt,reject⟩

theorem run_missing_width (word witness : List Bool) (bad : readUnary word = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start word witness) (some c) (word.length+1)) ∧
      c.l = none ∧ c.var.valid = false :=
  missing_width word { witness := witness } bad

end NPOracle.SATWitnessPreparationTM
