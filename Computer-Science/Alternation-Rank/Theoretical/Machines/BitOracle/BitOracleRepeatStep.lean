import Theoretical.Machines.BitOracle.BitOracleRepeatModel
import Theoretical.Machines.BitOracle.BitOracleTrace
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.BitOracleRepeat

open Turing StateTransition BitOracleTime Polynomial

noncomputable section

variable (M : Machine) (p r : Polynomial Nat) (O : List Bool → Bool)

abbrev RunsIn (a b : Cfg M p r) (n : Nat) (qs : List (List Bool) := []) :=
  TraceWithin ((machine M p r).step O) (machine M p r).queryAt a b n qs

theorem one {a b : Cfg M p r} (h : (machine M p r).step O a = some b)
    (quiet : (machine M p r).queryAt a = none := by rfl) : RunsIn M p r O a b 1 := by
  have ran := trace_single (ask := (machine M p r).queryAt) h
  rw [quiet] at ran
  exact ran

theorem follow {a b c : Cfg M p r} {m n : Nat} {xs ys : List (List Bool)}
    (h : RunsIn M p r O a b m xs) (g : RunsIn M p r O b c n ys) :
    RunsIn M p r O a c (m+n) (xs ++ ys) := h.follow g

theorem widen {a b : Cfg M p r} {m n : Nat} {xs : List (List Bool)}
    (h : RunsIn M p r O a b m xs) (bound : m ≤ n) : RunsIn M p r O a b n xs := h.widen bound

theorem refl (a : Cfg M p r) : RunsIn M p r O a a 0 := ⟨0,le_rfl,.refl a⟩

theorem command (l : Control) (v : Register M) (t : Tapes M) :
    (machine M p r).step O ⟨some (.inl l),v,t⟩ = some (TM2.stepAux (control M p r l) v t) := rfl

theorem local_run {K Q S : Type} {Γ : K → Type} [DecidableEq K]
    (phase : Phase M p r Γ Q S) (inj : Function.Injective phase.slot)
    (reg : ∀ s, phase.load (phase.save s) = s) (quiet : ∀ l, calls M p r (phase.label l) = false)
    (src : Q → TM2.Stmt Γ Q S) (code : ∀ l, instructions M p r (phase.label l) = StackPhaseLink.code phase (src l))
    (t : Tapes M) {a b : TM2.Cfg Γ Q S} {time : Nat}
    (ran : Nonempty (EvalsToInTime (TM2.step src) a (some b) time)) :
    RunsIn M p r O (StackPhaseLink.image phase t a) (StackPhaseLink.image phase t b) time := by
  refine (TraceWithin.of_ordinary_run ran).map (StackPhaseLink.image phase t) ?_ ?_
  case refine_2 =>
    rintro ⟨l,v,w⟩ d h
    cases l with
    | none => cases h
    | some l =>
      change (if calls M p r (phase.label l) then _ else none) = none
      simp only [quiet, Bool.false_eq_true, ↓reduceIte]
  rintro ⟨l,v,w⟩ d h
  cases l with
  | none => cases h
  | some l =>
    change (if calls M p r (phase.label l) then _ else _) = _
    simp only [quiet, Bool.false_eq_true, ↓reduceIte]
    exact StackPhaseLink.embed_step phase inj reg t src (instructions M p r) code h

theorem work_run (t : Tapes M) {a b : M.base.Cfg} {time : Nat} {qs : List (List Bool)}
    (ran : TraceWithin (M.step O) M.queryAt a b time qs) :
    RunsIn M p r O (StackPhaseLink.image (workPhase M p r) t a)
      (StackPhaseLink.image (workPhase M p r) t b) time qs := by
  let P := workPhase M p r
  have inj : Function.Injective P.slot := fun _ _ => Sum.inl.inj
  refine ran.map (fun c : M.base.Cfg => StackPhaseLink.image P t c) ?_ ?_
  case refine_2 =>
    rintro ⟨l,v,w⟩ d h
    cases l with
    | none => cases h
    | some l =>
      have read : StackPhaseLink.place P t w (.inl M.queryStack) = w M.queryStack :=
        StackPhaseLink.place_here P inj t w M.queryStack
      change (if M.calls l then some ((StackPhaseLink.place P t w (.inl M.queryStack)).map M.queryAlphabet)
        else none) = (if M.calls l then some ((w M.queryStack).map M.queryAlphabet) else none)
      rw [read]
  rintro ⟨l,v,w⟩ d h
  cases l with
  | none => cases h
  | some l =>
    let c : M.base.Cfg := ⟨some l,v,w⟩
    let reply := O ((w M.queryStack).map M.queryAlphabet)
    have read : (StackPhaseLink.image P t c).stk (.inl M.queryStack) = w M.queryStack :=
      StackPhaseLink.place_here P inj t w M.queryStack
    have step : TM2.stepAux (BitOracleReplay.instruction M l reply) v w = d := by
      cases e : M.calls l <;>
        simp [BitOracleReplay.instruction, Machine.step, e, FinTM2.step, TM2.step, reply] at h ⊢ <;>
        exact Option.some.inj h
    have sim := StackPhaseLink.code_aux P inj (fun _ => rfl) t (BitOracleReplay.instruction M l reply) v w
    rw [step] at sim
    change (if M.calls l then some (TM2.stepAux (StackPhaseLink.code P
      (M.resume l (O (((StackPhaseLink.image P t c).stk (.inl M.queryStack)).map M.queryAlphabet))))
      (StackPhaseLink.image P t c).var (StackPhaseLink.image P t c).stk)
      else some (TM2.stepAux (StackPhaseLink.code P (M.base.m l))
      (StackPhaseLink.image P t c).var (StackPhaseLink.image P t c).stk)) = _
    rw [read]
    cases e : M.calls l <;> simp only [BitOracleReplay.instruction,e,Bool.false_eq_true,↓reduceIte] at sim ⊢ <;>
      exact congrArg some sim

private theorem step_growth {a b : M.base.Cfg} (step : M.step O a = some b) (k : M.base.K) :
    (b.stk k).length ≤ (a.stk k).length + growth M := by
  obtain ⟨l,v,w⟩ := a
  cases l with
  | none => cases step
  | some l =>
    let _ := M.base.ΛFin
    let reply := O ((w M.queryStack).map M.queryAlphabet)
    have bound : StackRunSize.pushBound (BitOracleReplay.instruction M l reply) ≤ growth M :=
      Finset.le_sup (f := fun pair : M.base.Λ × Bool =>
        StackRunSize.pushBound (BitOracleReplay.instruction M pair.1 pair.2)) (Finset.mem_univ (l,reply))
    have eq : TM2.stepAux (BitOracleReplay.instruction M l reply) v w = b := by
      cases e : M.calls l <;>
        simp [BitOracleReplay.instruction, Machine.step, e, FinTM2.step, TM2.step, reply] at step ⊢ <;>
        exact Option.some.inj step
    rw [← eq]
    exact (StackRunSize.aux_length _ _ _ _).trans (Nat.add_le_add_left bound _)

theorem work_size {a b : M.base.Cfg} {n : Nat}
    (ran : Nonempty (EvalsToInTime (M.step O) a (some b) n)) (k : M.base.K) :
    (b.stk k).length ≤ (a.stk k).length + n * growth M := by
  obtain ⟨qs,m,le,trace⟩ := TraceWithin.of_run M.queryAt ran
  suffices (b.stk k).length ≤ (a.stk k).length + m * growth M from
    this.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  clear ran le
  induction trace with
  | refl => simp
  | next step _ ih =>
    have h := step_growth M O step k
    rw [Nat.add_mul,Nat.one_mul]
    omega

end

end NPOracle.BitOracleRepeat
