import Theoretical.Machines.Core.StackMicrostepTableauModel
import Theoretical.Machines.Core.StackMicrostepRow

namespace NPOracle.StackMicrostep

variable {K Λ σ Choice : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice]
variable {program : Program Γ Λ σ Choice} {time n : Nat}

omit [DecidableEq K] in
private theorem conforms_unique {row : Row program n} {s d : State Γ Λ σ}
    (hs : Conforms row s) (hd : Conforms row d) (fs : fitsColumns s.tapes n) (fd : fitsColumns d.tapes n) :
    s = d := by
  have control : s.control = d.control := (hs 0).1.symm.trans (hd 0).1
  have tapes : s.tapes = d.tapes :=
    stack_columns_injective fs fd (funext fun i => (hs i).2.symm.trans (hd i).2)
  cases s
  cases d
  simp_all

/-- A tableau whose initial row matches a genuine configuration can be
decoded all the way to the last row. No extra consistency assumption on
the symbols of subsequent rows is needed. -/
theorem decode_tableau {rows : Tableau program time n} (valid : TableauValid rows) {start : State Γ Λ σ}
    (first : Conforms (rows 0) start) (space : fitsColumns start.tapes n) :
    ∃ states, FittedTrace program n states ∧ states 0 = start ∧ ∀ t, Conforms (rows t) (states t) := by
  have fits (t : Fin (time + 1)) : ∃ s, fitsColumns s.tapes n ∧ Conforms (rows t) s := by
    induction t using Fin.induction with
    | zero => exact ⟨start, space, first⟩
    | succ t ih =>
      obtain ⟨s, sp, enc⟩ := ih
      obtain ⟨_, next, _, room, repr⟩ :=
        row_transition_sound (valid.rows t.castSucc) enc sp (valid.shift t.castSucc t.succ rfl)
      exact ⟨next, room, repr⟩
  choose states room repr using fits
  refine ⟨states, ⟨room, ?_⟩, conforms_unique (repr 0) first (room 0) space, repr⟩
  intro t u step
  obtain ⟨choice, next, executed, fits, agrees⟩ :=
    row_transition_sound (valid.rows t) (repr t) (room t) (valid.shift t u step)
  exact ⟨choice, executed.trans (congrArg some (conforms_unique agrees (repr u) fits (room u)))⟩

omit [Fintype Λ] [Fintype Choice] in
private theorem plan_for_move (s next : State Γ Λ σ) (choice : Option Choice)
    (move : transition program choice s = some next) :
    ∃ action, plan program choice s.control (fun k => (s.tapes k).head?) = some (next.control, action) ∧
      next.tapes = action.apply s.tapes := by
  unfold transition at move
  cases h : plan program choice s.control (fun k => (s.tapes k).head?) with
  | none => simp [h] at move
  | some cmd =>
    obtain ⟨q, action⟩ := cmd
    simp only [h, Option.map_some, Option.some.injEq] at move
    subst next
    exact ⟨action, rfl, rfl⟩

private theorem legal_headers (states : Fin (time + 1) → State Γ Λ σ) (run : FittedTrace program n states)
    (present : (states 0).control.phase.supported program) (halted : (states (Fin.last time)).control.phase = .ready none) :
    ∀ t, ∃ head : RowHeader program, head.current.val = (states t).control ∧
      finitePlan program head.choice head.current (fun k => ((states t).tapes k).head?) =
        some (head.following, head.action) ∧
      fitsColumns (head.action.apply (states t).tapes) n ∧
      ∀ u : Fin (time + 1), t.val + 1 = u.val →
        head.following.val = (states u).control ∧ head.action.apply (states t).tapes = (states u).tapes := by
  have good (t : Fin (time + 1)) : (states t).control.phase.supported program := by
    induction t using Fin.induction with
    | zero => exact present
    | succ i ih =>
      obtain ⟨c, move⟩ := run.transitions i.castSucc i.succ rfl
      obtain ⟨_, command, _⟩ := plan_for_move _ _ c move
      exact plan_supported program c _ _ ih command
  intro t
  by_cases h : t.val + 1 < time + 1
  · let u : Fin (time + 1) := ⟨t.val + 1, h⟩
    obtain ⟨c, move⟩ := run.transitions t u rfl
    obtain ⟨action, command, tapes⟩ := plan_for_move _ _ c move
    let head : RowHeader program := ⟨⟨(states t).control, good t⟩, c, ⟨(states u).control, good u⟩, action⟩
    refine ⟨head, rfl, ?_, tapes ▸ run.fits u, ?_⟩
    · unfold finitePlan
      change (plan program c (states t).control (fun k => ((states t).tapes k).head?)).bind _ = _
      simp only [command, Option.bind_some, dite_eq_left (good u)]
      rfl
    · intro v next
      have eq : u = v := Fin.ext next
      subst v
      exact ⟨rfl, tapes.symm⟩
  · have last : t = Fin.last time := Fin.ext (by have := t.isLt; change t.val = time; omega)
    let c : FiniteControl program := ⟨(states t).control, good t⟩
    refine ⟨⟨c, none, c, .keep⟩, rfl, ?_, run.fits t, ?_⟩
    · have stopped : (states t).control.phase = .ready none := last.symm ▸ halted
      have cmd : plan program none (states t).control (fun k => ((states t).tapes k).head?) =
          some ((states t).control, .keep) := by
        simp [plan, stopped]
      unfold finitePlan
      change (plan program none (states t).control (fun k => ((states t).tapes k).head?)).bind _ = _
      simp only [cmd, Option.bind_some, dite_eq_left (good t)]
      rfl
    · intro u edge
      exact False.elim (by have := u.isLt; omega)

/-- Encode a genuine bounded execution in horizontal windows with
row-constant control. The final halted row has a valid stay command. -/
theorem encode_tableau (states : Fin (time + 1) → State Γ Λ σ) (run : FittedTrace program n states)
    (present : (states 0).control.phase.supported program)
    (halted : (states (Fin.last time)).control.phase = .ready none) :
    ∃ rows : Tableau program time n, TableauValid rows ∧ ∀ t, Conforms (rows t) (states t) := by
  choose headers control command room agrees using legal_headers states run present halted
  let rows : Tableau program time n := fun t => makeRow (headers t) (states t).tapes
  refine ⟨rows, ⟨fun t => make_row_valid (headers t) _ (command t) (run.fits t) (room t), ?_⟩, ?_⟩
  · intro t u next i
    have cur : (headers t).following = (headers u).current := Subtype.ext ((agrees t u next).1.trans (control u).symm)
    change vertical (makeRow (headers t) (states t).tapes i) (makeRow (headers u) (states u).tapes i).center
    rw [← (agrees t u next).2]
    exact make_row_transition (headers t) (headers u) _ (run.fits t) cur i
  · intro t i
    exact ⟨control t, rfl⟩

end NPOracle.StackMicrostep
