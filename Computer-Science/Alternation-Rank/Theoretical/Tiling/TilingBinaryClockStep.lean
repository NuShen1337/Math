import Theoretical.Tiling.TilingBinaryClockStepModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

variable {n : Nat}

private theorem at_digit (pre : List Bool) (a : List Bool) :
    tapeSymbol (pre ++ a) (pre.length + 1) = (a[0]?).elim .blank .digit := by
  simp [tapeSymbol, List.getElem?_append_right]

private theorem config_ext {c d : Config Control Symbol n}
    (tape : c.tape = d.tape) (state : c.control = d.control) (head : c.head = d.head) : c = d := by
  cases c
  cases d
  simp_all

private theorem replace_digit (pre a b : List Bool) (unchanged : a.drop 1 = b.drop 1)
    (old : Fin (n + 1)) (oldAt : old.val = pre.length + 1) (i : Fin (n + 1)) :
    (if i = old then (b[0]?).elim .blank .digit else tapeSymbol (pre ++ a) i.val) =
      tapeSymbol (pre ++ b) i.val := by
  by_cases here : i = old
  · subst i
    simp [oldAt, at_digit]
  · simp only [ite_eq_right here]
    cases val : i.val with
    | zero => rfl
    | succ k =>
      by_cases before : k < pre.length
      · simp only [tapeSymbol, List.getElem?_append_left before]
      · have after : pre.length < k := by
          by_contra le
          exact here (Fin.ext (by omega))
        simp only [tapeSymbol, List.getElem?_append_right (Nat.le_of_lt after)]
        have eq : k - pre.length = (k - pre.length - 1) + 1 := by omega
        have rest := congrArg (fun bits : List Bool => bits[k - pre.length - 1]?) unchanged
        simpa only [List.getElem?_drop, Nat.add_comm 1, ← eq] using
          congrArg (fun b : Option Bool => b.elim Symbol.blank Symbol.digit) rest

private theorem digit_step (pre a b : List Bool) (unchanged : a.drop 1 = b.drop 1)
    (old next : Fin (n + 1)) (oldAt : old.val = pre.length + 1) (destination : Control)
    (direction : Direction) (shift : moves direction old next)
    (legal : allowed .carry ((a[0]?).elim .blank .digit)
      ⟨(b[0]?).elim .blank .digit, destination, direction⟩ = true) :
    step AcceptsAction (clockConfig (pre ++ a) .carry old) (clockConfig (pre ++ b) destination next) := by
  refine ⟨⟨(b[0]?).elim .blank .digit, destination, direction⟩, ?_, shift, ?_⟩
  · change allowed .carry (tapeSymbol (pre ++ a) old.val) _ = true
    rwa [oldAt, at_digit]
  · exact config_ext (funext (replace_digit pre a b unchanged old oldAt)) rfl rfl

/-- A carry across a one writes zero and advances to the next digit. -/
theorem carry_one (pre rest : List Bool) (old next : Fin (n + 1))
    (oldAt : old.val = pre.length + 1) (nextAt : next.val = old.val + 1) :
    step AcceptsAction (clockConfig (pre ++ true :: rest) .carry old)
      (clockConfig (pre ++ false :: rest) .carry next) :=
  digit_step pre (true :: rest) (false :: rest) rfl old next oldAt .carry .right nextAt.symm rfl

/-- The turn at a zero changes that digit to one and starts the rewind. -/
theorem finish_on_zero (pre rest : List Bool) (old next : Fin (n + 1))
    (oldAt : old.val = pre.length + 1) (nextAt : next.val + 1 = old.val) :
    step AcceptsAction (clockConfig (pre ++ false :: rest) .carry old)
      (clockConfig (pre ++ true :: rest) .rewind next) :=
  digit_step pre (false :: rest) (true :: rest) rfl old next oldAt .rewind .left nextAt rfl

theorem finish_on_blank (pre : List Bool) (old next : Fin (n + 1))
    (oldAt : old.val = pre.length + 1) (nextAt : next.val + 1 = old.val) :
    step AcceptsAction (clockConfig pre .carry old)
      (clockConfig (pre ++ [true]) .rewind next) := by
  simpa only [List.append_nil] using digit_step pre [] [true] rfl old next oldAt .rewind .left nextAt rfl

private theorem unchanged_tape (bits : List Bool) (state nextState : Control) (direction : Direction)
    (old next : Fin (n + 1)) (shift : moves direction old next)
    (legal : allowed state (tapeSymbol bits old.val) ⟨tapeSymbol bits old.val, nextState, direction⟩ = true) :
    step AcceptsAction (clockConfig bits state old) (clockConfig bits nextState next) := by
  refine ⟨⟨tapeSymbol bits old.val, nextState, direction⟩, legal, shift, ?_⟩
  refine config_ext (funext fun i => ?_) rfl rfl
  change (if i = old then tapeSymbol bits old.val else tapeSymbol bits i.val) = _
  split
  · next eq => subst i; rfl
  · rfl

theorem rewind_digit (bits : List Bool) (old next : Fin (n + 1))
    (typed : ∃ b, tapeSymbol bits old.val = .digit b) (nextAt : next.val + 1 = old.val) :
    step AcceptsAction (clockConfig bits .rewind old) (clockConfig bits .rewind next) := by
  apply unchanged_tape bits .rewind .rewind .left old next nextAt
  obtain ⟨b, hb⟩ := typed
  rw [hb]
  cases b <;> rfl

theorem rewind_marker (bits : List Bool) (next : Fin (n + 1)) (nextAt : next.val = 1) :
    step AcceptsAction (clockConfig bits .rewind 0) (clockConfig bits .carry next) := by
  exact unchanged_tape bits .rewind .carry .right 0 next nextAt.symm rfl

theorem start_counter (next : Fin (n + 1)) (nextAt : next.val = 1) :
    step AcceptsAction (⟨fun _ => .blank, .start, 0⟩ : Config Control Symbol n)
      (clockConfig [] .carry next) := by
  refine ⟨⟨.marker, .carry, .right⟩, rfl, nextAt.symm, ?_⟩
  refine config_ext (funext fun i => ?_) rfl rfl
  change (if i = 0 then Symbol.marker else Symbol.blank) = tapeSymbol [] i.val
  by_cases here : i = 0
  · subst i
    simp [tapeSymbol]
  · have positive : i.val ≠ 0 := fun zero => here (Fin.ext zero)
    cases val : i.val with
    | zero => contradiction
    | succ k => simp [here, tapeSymbol]

end NPOracle.GridTiling.TapeMachine.BinaryClock
