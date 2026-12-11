import Theoretical.Tiling.TilingLegalTM

namespace NPOracle.GridTiling.TilingLegalTM

open Turing StateTransition

/-- Replace only the instruction at the selected comparison's exit. -/
def redirectComparison (c : Call) (next : Code) (l : Label) : Code :=
  if l = .after c then next else instructions l

private abbrev sourceStep : Cfg → Option Cfg := TM2.step instructions

private def Call.order : Call → Nat
  | .rowInside => 0
  | .colInside => 1
  | .rowFirst => 2
  | .rowLast => 3
  | .colFirst => 4
  | .colLast => 5

private def labelOrder : Option Label → Nat
  | none => 14
  | some .start => 0
  | some .reverseOutput => 13
  | some (.after c) => 2 * c.order + 2
  | some (.prepare c) | some (.copyWord c) | some (.restoreWord c)
  | some (.copyWidth c) | some (.restoreWidth c) | some (.compare c _)
  | some (.drain c) | some (.clearRaw c) | some (.clearBase c) => 2 * c.order + 1

private def admissible (P : Option Label → Prop) : Code → Prop
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => admissible P q
  | .branch _ q n => admissible P q ∧ admissible P n
  | .goto f => ∀ r, P (some (f r))
  | .halt => P none

private theorem admissible_result {P : Option Label → Prop} {q : Code}
    (h : admissible P q) (r : Register) (t : (k : Stack) → List (Alphabet k)) :
    P (TM2.stepAux q r t).l := by
  induction q generalizing r t with
  | push k f q ih | peek k f q ih | pop k f q ih => apply ih h
  | load f q ih => apply ih h
  | branch f y n ihy ihn =>
    cases eq : f r
    · simpa [TM2.stepAux, eq] using ihn h.2 r t
    · simpa [TM2.stepAux, eq] using ihy h.1 r t
  | goto f => exact h _
  | halt => exact h

@[simp] private theorem admissible_emit (P : Option Label → Prop) (bits : List Bool) (q : Code) :
    admissible P (emit bits q) ↔ admissible P q := by
  induction bits with
  | nil => rfl
  | cons _ bits ih => exact ih

private theorem admissible_compare (P : Option Label → Prop) (c : Call)
    (h : ∀ l, P (some (.compare c l))) (s : P (some (.drain c))) (q : TilingComparisonTM.Code) :
    admissible P (StackBlockLink.code (.compare c) (.drain c) q) := by
  induction q with
  | push k f q ih | peek k f q ih | pop k f q ih => exact ih
  | load f q ih => exact ih
  | branch f y n ihy ihn => exact ⟨ihy, ihn⟩
  | goto f => exact fun r => h (f r)
  | halt => exact fun _ => s

private theorem strict_after (c : Call) :
    admissible (fun l => labelOrder (some (.after c)) < labelOrder l) (instructions (.after c)) := by
  cases c <;> simp [instructions, admissible, jump, labelOrder, Call.next, Call.order]

private theorem admissible_order (l : Label) :
    admissible (fun next => labelOrder (some l) ≤ labelOrder next) (instructions l) := by
  cases l with
  | compare c l =>
    exact admissible_compare (fun next => labelOrder (some (.compare c l)) ≤ labelOrder next)
      c (fun _ => le_rfl) le_rfl (TilingComparisonTM.instructions l)
  | after c =>
    cases c <;> simp [instructions, admissible, jump, labelOrder, Call.next, Call.order]
  | restoreWord c =>
    cases c <;> simp [instructions, admissible, readBit, jump, labelOrder, Call.column, Call.order]
  | prepare c | copyWord c | copyWidth c | restoreWidth c | drain c | clearRaw c | clearBase c =>
    simp [instructions, admissible, readBit, readUnit, jump, labelOrder]
  | start | reverseOutput =>
    simp [instructions, admissible, readBit, jump, labelOrder, Call.order]

private theorem rank_step {x y : Cfg} (h : sourceStep x = some y) :
    labelOrder x.l ≤ labelOrder y.l := by
  obtain ⟨l, r, t⟩ := x
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (instructions l) r t) = some y at h
    obtain rfl := Option.some.inj h
    exact admissible_result (admissible_order l) r t

private theorem rank_exit {x y : Cfg} {c : Call} (h : sourceStep x = some y) (hc : x.l = some (.after c)) :
    labelOrder x.l < labelOrder y.l := by
  obtain ⟨l, r, t⟩ := x
  change l = _ at hc
  subst l
  change some (TM2.stepAux (instructions (.after c)) r t) = some y at h
  obtain rfl := Option.some.inj h
  exact admissible_result (strict_after c) r t

private theorem option_step (n : Nat) :
    (flip bind sourceStep)^[n] (none : Option Cfg) = none :=
  Function.iterate_fixed (f := flip bind sourceStep) (x := none) rfl n

private theorem rank_run (n : Nat) {x y : Cfg} (h : (flip bind sourceStep)^[n] (some x) = some y) :
    labelOrder x.l ≤ labelOrder y.l := by
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    rw [e]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind sourceStep)^[n] (sourceStep x) = _ at h
    cases hs : sourceStep x with
    | none => rw [hs, option_step n] at h; cases h
    | some t =>
      rw [hs] at h
      exact (rank_step hs).trans (ih h)

private theorem redirect_step (c : Call) (next : Code) (x : Cfg) (h : x.l ≠ some (.after c)) :
    TM2.step (redirectComparison c next) x = sourceStep x := by
  obtain ⟨l, r, t⟩ := x
  cases l with
  | none => rfl
  | some l =>
    have ne : l ≠ .after c := fun e => h (congrArg some e)
    change some (TM2.stepAux (redirectComparison c next l) r t) = some (TM2.stepAux (instructions l) r t)
    simp [redirectComparison, ne]

private theorem redirect_run (c : Call) (next : Code) (n : Nat) {x y : Cfg}
    (hy : y.l = some (.after c)) (h : (flip bind sourceStep)^[n] (some x) = some y) :
    (flip bind (TM2.step (redirectComparison c next)))^[n] (some x) = some y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind sourceStep)^[n] (sourceStep x) = _ at h
    change (flip bind (TM2.step (redirectComparison c next)))^[n] (TM2.step (redirectComparison c next) x) = _
    cases hs : sourceStep x with
    | none => rw [hs, option_step n] at h; cases h
    | some t =>
      rw [hs] at h
      have ne : x.l ≠ some (.after c) := by
        intro hx
        have lt := rank_exit hs hx
        have le := rank_run n h
        rw [hx] at lt
        rw [hy] at le
        exact (Nat.not_lt_of_ge le) lt
      rw [redirect_step c next x ne, hs]
      exact ih h

/-- A comparison can be used as a timed subroutine with an arbitrary exit
instruction. Each earlier step is the original comparison controller step. -/
theorem run_redirected_comparison (c : Call) (next : Code) (s : Tapes) (w : Nat)
    (hw : s.width = List.replicate w ()) (hs : s.scratch = []) (hu : s.savedWidth = [])
    (hlen : (s.word c.bound).length = w) :
    Nonempty (EvalsToInTime (TM2.step (redirectComparison c next)) (ready (.prepare c) s)
      (some (ready (.after c) { s with reversed := (callBits c w (s.word c.bound)).reverse ++ s.reversed }))
      (200 * (w + 1) ^ 3)) := by
  obtain ⟨run⟩ := run_comparison_call c s w hw hs hu hlen
  exact ⟨⟨⟨run.steps, redirect_run c next run.steps rfl run.evals_in_steps⟩, run.steps_le_m⟩⟩

end NPOracle.GridTiling.TilingLegalTM
