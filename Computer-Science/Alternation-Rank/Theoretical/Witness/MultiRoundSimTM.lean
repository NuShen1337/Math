import Theoretical.Witness.MultiRoundSimModel
import Theoretical.Machines.Core.IteratedGenerator
import Theoretical.Machines.BitOracle.BitOracleRepeat
import Theoretical.Machines.SAT.RawSATBatchMachineTrace
import Theoretical.Machines.BitOracle.BitWriterState

namespace NPOracle.MultiRoundSim

open Turing StateTransition Polynomial BitOracleTime BitEmit SATQueryCertificate

namespace IteratedOracle

noncomputable section

variable (R : Machine)

inductive Aux where
  | source | counter | scratch | result
  deriving DecidableEq

instance : Fintype Aux :=
  Fintype.ofList [.source, .counter, .scratch, .result] (by intro a; cases a <;> simp)

inductive Control where
  | count | reverse | next | restore | drain | finish
  deriving DecidableEq

instance : Fintype Control :=
  Fintype.ofList [.count, .reverse, .next, .restore, .drain, .finish] (by intro c; cases c <;> simp)

abbrev Stack := R.base.K ⊕ Aux

instance : DecidableEq (Stack R) :=
  let _ := R.base.kDecidableEq
  inferInstanceAs (DecidableEq (R.base.K ⊕ Aux))

abbrev Label := Control ⊕ R.base.Λ ⊕ StackClearTM.Label (BitOracleRepeat.slots R)
abbrev Reg := R.base.σ ⊕ (Bool × Option Bool)

abbrev Alphabet : Stack R → Type
  | .inl k => R.base.Γ k
  | .inr _ => Bool

abbrev Cfg := TM2.Cfg (Alphabet R) (Label R) (Reg R)
abbrev Code := TM2.Stmt (Alphabet R) (Label R) (Reg R)
abbrev Tapes := (k : Stack R) → List (Alphabet R k)
abbrev Work := (k : R.base.K) → List (R.base.Γ k)
abbrev Phase {K : Type} (Γ : K → Type) (Q S : Type) :=
  StackPhaseLink.Phase Γ Q S (Alphabet R) (Label R) (Reg R)

def localReg : Reg R → Bool × Option Bool := Sum.elim (fun _ => (false, none)) id
def bit (r : Reg R) : Bool := (localReg R r).2.getD false
def present (r : Reg R) : Bool := (localReg R r).2.isSome
def jump (l : Label R) : Code R := .load (fun _ => .inr (false, none)) (.goto fun _ => l)

def workPhase : Phase R R.base.Γ R.base.Λ R.base.σ where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => R.base.initialState)
  save := .inl
  label l := .inr (.inl l)
  stop := .inl .drain

def clearPhase : Phase R R.base.Γ (StackClearTM.Label (BitOracleRepeat.slots R)) Bool where
  slot := .inl
  alphabet _ := rfl
  load r := (localReg R r).1
  save b := .inr (b, none)
  label l := .inr (.inr l)
  stop := .inl .next

def control : Control → Code R
  | .count => .pop (.inr .source) (fun _ v => .inr (false, v)) (.branch (bit R)
      (.push (.inr .counter) (fun _ => true) (jump R (.inl .count))) (jump R (.inl .reverse)))
  | .reverse => .pop (.inr .source) (fun _ b => .inr (false, b)) (.branch (present R)
      (.push (.inr .scratch) (bit R) (jump R (.inl .reverse))) (jump R (.inl .next)))
  | .next => .pop (.inr .counter) (fun _ v => .inr (false, v))
      (.branch (present R) (jump R (.inl .restore)) (jump R (.inl .finish)))
  | .restore => .pop (.inr .scratch) (fun _ b => .inr (false, b)) (.branch (present R)
      (.push (.inl R.base.k₀) (fun r => R.inputAlphabet.symm (bit R r)) (jump R (.inl .restore)))
      (.load (fun _ => .inl R.base.initialState) (.goto fun _ => .inr (.inl R.base.main))))
  | .drain => .pop (.inl R.base.k₁) (fun _ b => .inr (false, b.map R.outputAlphabet))
      (.branch (present R)
        (.push (.inr .scratch) (bit R) (jump R (.inl .drain)))
        (jump R (.inr (.inr 0))))
  | .finish => .pop (.inr .scratch) (fun _ b => .inr (false, b)) (.branch (present R)
      (.push (.inr .result) (bit R) (jump R (.inl .finish)))
      (.load (fun _ => .inr (false, none)) .halt))

def instructions : Label R → Code R
  | .inl c => control R c
  | .inr (.inl l) => StackPhaseLink.code (workPhase R) (R.base.m l)
  | .inr (.inr l) => StackPhaseLink.code (clearPhase R) (StackClearTM.instructions _ l)

def calls : Label R → Bool
  | .inr (.inl l) => R.calls l
  | _ => false

def resume : Label R → Bool → Code R
  | .inr (.inl l), b => StackPhaseLink.code (workPhase R) (R.resume l b)
  | _, _ => .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : Machine where
  base := {
    K := Stack R
    Γ := Alphabet R
    Λ := Label R
    σ := Reg R
    k₀ := .inr .source
    k₁ := .inr .result
    main := .inl .count
    initialState := .inr (false, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions R
  }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .inl R.queryStack
  queryAlphabet := R.queryAlphabet
  calls := calls R
  resume := resume R

def perRound (T : Polynomial Nat) : Polynomial Nat :=
  C 2 * X + C 3 + T + (C (BitOracleRepeat.slots R).length *
    (X + T * C (BitOracleRepeat.growth R) + C 1) + C 1)

def clock (T : Polynomial Nat) : Polynomial Nat :=
  C 3 * X + C 4 + X * perRound R T

abbrev RunsIn (O : List Bool → Bool) (a b : Cfg R) (n : Nat) (qs : List (List Bool) := []) :=
  TraceWithin ((machine R).step O) (machine R).queryAt a b n qs

private def bank (m : Nat) (work : Work R) (src rev out : List Bool) : Tapes R
  | .inl k => work k
  | .inr .source => src
  | .inr .counter => List.replicate m true
  | .inr .scratch => rev
  | .inr .result => out

private def stage (m : Nat) (label : Control) (src rev out : List Bool) : Cfg R :=
  ⟨some (.inl label), .inr (false, none), bank R m (fun _ => []) src rev out⟩

private def last (out : List Bool) : Cfg R :=
  ⟨none, .inr (false, none), bank R 0 (fun _ => []) [] [] out⟩

private def loading (m : Nat) (bits scratch : List Bool) : Cfg R :=
  ⟨some (.inl .restore), .inr (false, none),
    bank R m (BitOracleReplay.initial R bits).stk [] scratch []⟩

private def working (m : Nat) (c : R.base.Cfg) : Cfg R :=
  ⟨some (c.l.elim (.inl .drain) (fun l => .inr (.inl l))), .inl c.var, bank R m c.stk [] [] []⟩

private def clearing (m : Nat) (work : Work R) (rev : List Bool) : Cfg R :=
  ⟨some (.inr (.inr 0)), .inr (false, none), bank R m work [] rev []⟩

private theorem one {O : List Bool → Bool} {a b : Cfg R} (h : (machine R).step O a = some b)
    (quiet : (machine R).queryAt a = none) : RunsIn R O a b 1 := by
  have ran := trace_single (ask := (machine R).queryAt) h
  rwa [quiet] at ran

private theorem strip (O : List Bool → Bool) (m : Nat) (w : List Bool) :
    RunsIn R O (stage R m .count w [] [])
      (stage R (m + (IteratedGenerator.split w).1) .reverse (IteratedGenerator.split w).2 [] [])
      ((IteratedGenerator.split w).1 + 1) := by
  induction w generalizing m with
  | nil =>
    refine one R ?_ rfl
    simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
      bit, localReg, TM2.stepAux, stage, bank, IteratedGenerator.split]
    congr 2; funext k; rcases k with k | a
    · simp [Function.update, bank]
    · cases a <;> simp [Function.update, bank]
  | cons b w ih =>
    cases b with
    | false =>
      refine one R ?_ rfl
      simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
        bit, localReg, TM2.stepAux, stage, bank, IteratedGenerator.split]
      congr 2; funext k; rcases k with k | a
      · simp [Function.update, bank]
      · cases a <;> simp [Function.update, bank]
    | true =>
      have st : (machine R).step O (stage R m .count (true :: w) [] []) =
          some (stage R (m + 1) .count w [] []) := by
        simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
          bit, localReg, TM2.stepAux, stage, bank]
        congr 2; funext k; rcases k with k | a
        · simp [Function.update, bank]
        · cases a <;> simp [Function.update, bank, List.replicate_succ]
      simp only [IteratedGenerator.split,
        show m + ((IteratedGenerator.split w).1 + 1) = m + 1 + (IteratedGenerator.split w).1 by omega]
      exact ((one R st rfl).follow (ih (m + 1))).widen (by omega)

private theorem reverse (O : List Bool → Bool) (m : Nat) (src scratch : List Bool) :
    RunsIn R O (stage R m .reverse src scratch [])
      (stage R m .next [] (src.reverse ++ scratch) []) (src.length + 1) := by
  induction src generalizing scratch with
  | nil =>
    refine one R ?_ rfl
    simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
      present, localReg, TM2.stepAux, stage, bank]
    congr 2; funext k; rcases k with k | a
    · simp [Function.update, bank]
    · cases a <;> simp [Function.update, bank]
  | cons b src ih =>
    have st : (machine R).step O (stage R m .reverse (b :: src) scratch []) =
        some (stage R m .reverse src (b :: scratch) []) := by
      simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
        bit, present, localReg, TM2.stepAux, stage, bank]
      congr 2; funext k; rcases k with k | a
      · simp [Function.update, bank]
      · cases a <;> simp [Function.update, bank]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((one R st rfl).follow (ih _)).widen (by omega)

private theorem next_step (O : List Bool → Bool) (m : Nat) (rev : List Bool) :
    RunsIn R O (stage R (m + 1) .next [] rev []) (loading R m [] rev) 1 := by
  refine one R ?_ rfl
  simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
    present, localReg, TM2.stepAux, stage, loading, bank, BitOracleReplay.initial]
  congr 2; funext k; rcases k with k | a
  · by_cases e : k = R.base.k₀
    · subst k; simp [Function.update, bank]
    · simp [Function.update, bank, BitMachineCompose.init_else _ _ e]
  · cases a <;> simp [Function.update, bank]

private theorem restore (O : List Bool → Bool) (m : Nat) (bits scratch : List Bool) :
    RunsIn R O (loading R m bits scratch)
      (working R m (BitOracleReplay.initial R (scratch.reverse ++ bits)))
      (scratch.length + 1) := by
  induction scratch generalizing bits with
  | nil =>
    refine one R ?_ rfl
    simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
      present, localReg, TM2.stepAux, loading, working, bank, BitOracleReplay.initial]
    congr 2; funext k; rcases k with k | a
    · simp [Function.update, bank]
    · cases a <;> simp [Function.update, bank]
  | cons b scratch ih =>
    have st : (machine R).step O (loading R m bits (b :: scratch)) =
        some (loading R m (b :: bits) scratch) := by
      simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
        bit, present, localReg, TM2.stepAux, loading, bank, BitOracleReplay.initial]
      congr 2; funext k; rcases k with k | a
      · by_cases e : k = R.base.k₀
        · subst k; simp [bank, Function.update, BitMachineCompose.init_at]
        · simp [bank, Function.update, e, BitMachineCompose.init_else _ _ e]
      · cases a <;> simp [Function.update, bank]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((one R st rfl).follow (ih _)).widen (by omega)

private theorem work_run (O : List Bool → Bool) (t : Tapes R) {a b : R.base.Cfg}
    {time : Nat} {qs : List (List Bool)}
    (ran : TraceWithin (R.step O) R.queryAt a b time qs) :
    RunsIn R O (StackPhaseLink.image (workPhase R) t a)
      (StackPhaseLink.image (workPhase R) t b) time qs := by
  let _ := R.base.kDecidableEq
  let P := workPhase R
  have inj : Function.Injective P.slot := fun _ _ => Sum.inl.inj
  refine ran.map (fun c : R.base.Cfg => StackPhaseLink.image P t c) ?_ ?_
  case refine_2 =>
    rintro ⟨l, v, w⟩ d h
    cases l with
    | none => cases h
    | some l =>
      have read : StackPhaseLink.place P t w (.inl R.queryStack) = w R.queryStack :=
        StackPhaseLink.place_here P inj t w R.queryStack
      change (if R.calls l then
          some ((StackPhaseLink.place P t w (.inl R.queryStack)).map R.queryAlphabet)
        else none) =
        (if R.calls l then some ((w R.queryStack).map R.queryAlphabet) else none)
      rw [read]
  rintro ⟨l, v, w⟩ d h
  cases l with
  | none => cases h
  | some l =>
    let c : R.base.Cfg := ⟨some l, v, w⟩
    let reply := O ((w R.queryStack).map R.queryAlphabet)
    have read : (StackPhaseLink.image P t c).stk (.inl R.queryStack) = w R.queryStack :=
      StackPhaseLink.place_here P inj t w R.queryStack
    have step : TM2.stepAux (BitOracleReplay.instruction R l reply) v w = d := by
      cases e : R.calls l <;>
        simp [BitOracleReplay.instruction, Machine.step, e, FinTM2.step, TM2.step, reply] at h ⊢ <;>
        exact Option.some.inj h
    have sim := StackPhaseLink.code_aux P inj (fun _ => rfl) t
      (BitOracleReplay.instruction R l reply) v w
    rw [step] at sim
    change (if R.calls l then some (TM2.stepAux (StackPhaseLink.code P
      (R.resume l (O (((StackPhaseLink.image P t c).stk (.inl R.queryStack)).map R.queryAlphabet))))
      (StackPhaseLink.image P t c).var (StackPhaseLink.image P t c).stk)
      else some (TM2.stepAux (StackPhaseLink.code P (R.base.m l))
      (StackPhaseLink.image P t c).var (StackPhaseLink.image P t c).stk)) = _
    rw [read]
    cases e : R.calls l <;>
      simp only [BitOracleReplay.instruction, e, Bool.false_eq_true, ↓reduceIte] at sim ⊢ <;>
      exact congrArg some sim

private theorem invoke (O : List Bool → Bool) (m : Nat) {a b : R.base.Cfg}
    {time : Nat} {qs : List (List Bool)}
    (ran : TraceWithin (R.step O) R.queryAt a b time qs) :
    RunsIn R O (working R m a) (working R m b) time qs := by
  let _ := R.base.kDecidableEq
  let P := workPhase R
  let t := bank R m (fun _ => []) [] [] []
  have eq (c : R.base.Cfg) : StackPhaseLink.image P t c = working R m c := by
    refine congrArg (TM2.Cfg.mk _ (.inl c.var : Reg R)) ?_
    apply StackPhaseLink.place_agrees P (fun _ _ => Sum.inl.inj)
    · exact fun _ => rfl
    · rintro (k | a) out
      · exact False.elim (out ⟨k, rfl⟩)
      · cases a <;> rfl
  rw [← eq, ← eq]
  exact work_run R O t ran

private theorem drain (O : List Bool → Bool) (m : Nat) (work : Work R)
    (rev : List Bool) (out : List (R.base.Γ R.base.k₁)) (r : Reg R) :
    let _ := R.base.kDecidableEq
    RunsIn R O ⟨some (.inl .drain), r, bank R m (Function.update work R.base.k₁ out) [] rev []⟩
      (clearing R m (Function.update work R.base.k₁ [])
        ((out.map R.outputAlphabet).reverse ++ rev))
      (out.length + 1) := by
  induction out generalizing rev r with
  | nil =>
    refine one R ?_ rfl
    simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
      present, localReg, TM2.stepAux, clearing, bank]
    congr 2; funext k; rcases k with k | a
    · by_cases e : k = R.base.k₁
      · subst k; simp [Function.update, bank]
      · simp [Function.update, bank, e]
    · cases a <;> simp [Function.update, bank]
  | cons x xs ih =>
    have st : (machine R).step O
        ⟨some (.inl .drain), r, bank R m (Function.update work R.base.k₁ (x :: xs)) [] rev []⟩ =
        some ⟨some (.inl .drain), .inr (false, none),
          bank R m (Function.update work R.base.k₁ xs) [] (R.outputAlphabet x :: rev) []⟩ := by
      simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
        bit, present, localReg, TM2.stepAux, bank]
      congr 2; funext k; rcases k with k | a
      · by_cases e : k = R.base.k₁
        · subst k; simp [Function.update, bank]
        · simp [Function.update, bank, e]
      · cases a <;> simp [Function.update, bank]
    rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((one R st rfl).follow (ih _ _)).widen (by omega)

private theorem erase (O : List Bool → Bool) (m : Nat) (work : Work R) (rev : List Bool)
    (size : Nat) (h : ∀ k, (work k).length ≤ size) :
    RunsIn R O (clearing R m work rev) (stage R m .next [] rev [])
      ((BitOracleRepeat.slots R).length * (size + 1) + 1) := by
  let _ := R.base.kFin
  let _ := R.base.kDecidableEq
  let _ := R.base.Γk₀Fin
  let P := clearPhase R
  have inj : Function.Injective P.slot := fun _ _ => Sum.inl.inj
  let t := bank R m work [] rev []
  have raw := StackClearTM.run_clear (BitOracleRepeat.slots R) R.base.k₀ R.base.k₁ work size h
  have run : RunsIn R O (StackPhaseLink.image P t (StackClearTM.ready _ 0 work))
      (StackPhaseLink.image P t (StackClearTM.final _ work))
      ((BitOracleRepeat.slots R).length * (size + 1) + 1) := by
    refine (TraceWithin.of_ordinary_run raw).map (StackPhaseLink.image P t) ?_ ?_
    · rintro ⟨l, v, w⟩ d hstep
      cases l with
      | none => cases hstep
      | some l =>
        change (if calls R (P.label l) then _ else _) = _
        exact StackPhaseLink.embed_step P inj (fun _ => rfl) t
          (StackClearTM.instructions _) (instructions R) (fun _ => rfl) hstep
    · rintro ⟨l, v, w⟩ d hstep
      cases l with
      | none => cases hstep
      | some l => rfl
  have start : StackPhaseLink.image P t (StackClearTM.ready _ 0 work) = clearing R m work rev := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false, none) : Reg R)) ?_
    exact StackPhaseLink.place_agrees P inj _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
  have stop : StackPhaseLink.image P t (StackClearTM.final _ work) =
      stage R m .next [] rev [] := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false, none) : Reg R)) ?_
    apply StackPhaseLink.place_agrees P inj
    · intro k
      change [] = StackClearTM.erased (BitOracleRepeat.slots R) work k
      simp [StackClearTM.erased, BitOracleRepeat.slots]
    · rintro (k | a) out
      · exact False.elim (out ⟨k, rfl⟩)
      · cases a <;> rfl
  rwa [start, stop] at run

private theorem done_step (O : List Bool → Bool) (rev : List Bool) :
    RunsIn R O (stage R 0 .next [] rev []) (stage R 0 .finish [] rev []) 1 := by
  refine one R ?_ rfl
  simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
    present, localReg, TM2.stepAux, stage, bank]
  congr 2; funext k; rcases k with k | a
  · simp [Function.update, bank]
  · cases a <;> simp [Function.update, bank]

private theorem finish (O : List Bool → Bool) (rev out : List Bool) :
    RunsIn R O (stage R 0 .finish [] rev out) (last R (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil =>
    refine one R ?_ rfl
    simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
      present, localReg, TM2.stepAux, stage, last, bank]
    congr 2; funext k; rcases k with k | a
    · simp [Function.update, bank]
    · cases a <;> simp [Function.update, bank]
  | cons b rev ih =>
    have st : (machine R).step O (stage R 0 .finish [] (b :: rev) out) =
        some (stage R 0 .finish [] rev (b :: out)) := by
      simp [machine, Machine.step, FinTM2.step, TM2.step, calls, instructions, control, jump,
        bit, present, localReg, TM2.stepAux, stage, bank]
      congr 2; funext k; rcases k with k | a
      · simp [Function.update, bank]
      · cases a <;> simp [Function.update, bank]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ((one R st rfl).follow (ih _)).widen (by omega)

def iterTrace (out : List Bool → List Bool) (tr : List Bool → List (List Bool))
    (s : List Bool) : Nat → List (List Bool)
  | 0 => []
  | k + 1 => iterTrace out tr s k ++ tr (out^[k] s)

private theorem iterTrace_succ_left (out : List Bool → List Bool)
    (tr : List Bool → List (List Bool)) (s : List Bool) (k : Nat) :
    tr s ++ iterTrace out tr (out s) k = iterTrace out tr s (k + 1) := by
  induction k with
  | zero => simp [iterTrace]
  | succ k ih =>
    simp only [iterTrace, ← List.append_assoc, ih, Function.iterate_succ_apply]

theorem cycle (O : List Bool → Bool) (T : Polynomial Nat) (m n : Nat)
    {w out : List Bool} {qs : List (List Bool)}
    (hw : w.length ≤ n) (ho : out.length ≤ n)
    (hR : ∃ c, TraceWithin (R.step O) R.queryAt (BitOracleReplay.initial R w) c
        (T.eval w.length) qs ∧ c.l = none ∧ (c.stk R.base.k₁).map R.outputAlphabet = out) :
    RunsIn R O (stage R (m + 1) .next [] w.reverse [])
      (stage R m .next [] out.reverse []) ((perRound R T).eval n) qs := by
  let := R.base.kDecidableEq
  obtain ⟨c, ran, halt, hout⟩ := hR
  have ht : T.eval w.length ≤ T.eval n := RawSATBatch.nat_polynomial_eval_monotone T hw
  have load := restore R O m [] w.reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at load
  have mid := invoke R O m (ran.widen ht)
  have dr : RunsIn R O ⟨some (.inl .drain), .inl c.var, bank R m c.stk [] [] []⟩
      (clearing R m (Function.update c.stk R.base.k₁ []) out.reverse)
      ((c.stk R.base.k₁).length + 1) := by
    simpa only [Function.update_eq_self, hout, List.append_nil] using
      drain R O m c.stk [] (c.stk R.base.k₁) (.inl c.var)
  have atDrain : working R m c = ⟨some (.inl .drain), .inl c.var, bank R m c.stk [] [] []⟩ := by
    simp [working, halt]
  rw [← atDrain] at dr
  have size (k : R.base.K) :
      (Function.update c.stk R.base.k₁ [] k).length ≤ n + T.eval n * BitOracleRepeat.growth R := by
    by_cases e : k = R.base.k₁
    · subst k; simp
    · rw [Function.update_of_ne e]
      have ws := BitOracleRepeat.work_size R O (ran.widen ht).to_run k
      refine ws.trans (Nat.add_le_add_right ?_ _)
      by_cases e0 : k = R.base.k₀
      · subst k; simp [BitOracleReplay.initial, BitMachineCompose.init_at, hw]
      · simp [BitOracleReplay.initial, BitMachineCompose.init_else _ _ e0]
  have cl := erase R O m (Function.update c.stk R.base.k₁ []) out.reverse _ size
  have full := ((((next_step R O m w.reverse).follow load).follow mid).follow dr).follow cl
  simp only [List.nil_append, List.append_nil] at full
  have hlen : (c.stk R.base.k₁).length = out.length := by rw [← hout, List.length_map]
  refine full.widen ?_
  simp only [perRound, eval_add, eval_mul, eval_C, eval_X, hlen]
  omega

theorem run (O : List Bool → Bool) (T : Polynomial Nat)
    {out : List Bool → List Bool} {tr : List Bool → List (List Bool)}
    (hR : TracedComputesIn R O T out tr)
    (Inv : List Bool → Prop)
    (hInv : ∀ s, Inv s → Inv (out s) ∧ (out s).length ≤ s.length)
    (w : List Bool) (hw : Inv (IteratedGenerator.split w).2) :
    let p := IteratedGenerator.split w
    ∃ c, TraceWithin ((machine R).step O) (machine R).queryAt
        (initList (machine R).base (w.map (machine R).inputAlphabet.symm)) c
        ((clock R T).eval w.length) (iterTrace out tr p.2 p.1) ∧
      c.l = none ∧ (c.stk (machine R).base.k₁).map (machine R).outputAlphabet = out^[p.1] p.2 := by
  let _ := R.base.kDecidableEq
  dsimp only
  have rounds : ∀ k s, Inv s → s.length ≤ w.length →
      RunsIn R O (stage R k .next [] s.reverse [])
        (stage R 0 .next [] (out^[k] s).reverse [])
        (k * (perRound R T).eval w.length) (iterTrace out tr s k) ∧
      (out^[k] s).length ≤ w.length := by
    intro k
    induction k with
    | zero =>
      intro s _ hs
      exact ⟨by rw [Nat.zero_mul]; exact ⟨0, le_rfl, .refl _⟩, hs⟩
    | succ k ih =>
      intro s hs hsl
      obtain ⟨hs', hle⟩ := hInv s hs
      have step := cycle R O T k w.length hsl (hle.trans hsl) (hR s)
      obtain ⟨rest, rlen⟩ := ih (out s) hs' (hle.trans hsl)
      rw [Function.iterate_succ_apply, Nat.succ_mul, Nat.add_comm (k * _),
        ← iterTrace_succ_left]
      exact ⟨step.follow rest, rlen⟩
  have len := IteratedGenerator.split_length w
  have head := strip R O 0 w
  rw [Nat.zero_add] at head
  have setup := reverse R O (IteratedGenerator.split w).1 (IteratedGenerator.split w).2 []
  rw [List.append_nil] at setup
  obtain ⟨body, blen⟩ := rounds (IteratedGenerator.split w).1 (IteratedGenerator.split w).2
    hw (by omega)
  let res := out^[(IteratedGenerator.split w).1] (IteratedGenerator.split w).2
  have tail := (done_step R O res.reverse).follow (finish R O res.reverse [])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at tail
  have full := ((head.follow setup).follow body).follow tail
  simp only [List.nil_append, List.append_nil] at full
  have startEq : initList (machine R).base (w.map (machine R).inputAlphabet.symm) =
      stage R 0 .count w [] [] := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false, none) : Reg R)) ?_
    funext k; rcases k with k | a
    · exact BitMachineCompose.init_else (machine R).base (w.map (machine R).inputAlphabet.symm)
        (k := .inl k) Sum.inl_ne_inr
    · cases a
      · exact (BitMachineCompose.init_at (machine R).base (w.map (machine R).inputAlphabet.symm)).trans
          (List.map_id w)
      · exact BitMachineCompose.init_else (machine R).base (w.map (machine R).inputAlphabet.symm)
          (k := .inr .counter) (fun h => by cases h)
      · exact BitMachineCompose.init_else (machine R).base (w.map (machine R).inputAlphabet.symm)
          (k := .inr .scratch) (fun h => by cases h)
      · exact BitMachineCompose.init_else (machine R).base (w.map (machine R).inputAlphabet.symm)
          (k := .inr .result) (fun h => by cases h)
  refine ⟨last R res, ?_, rfl, List.map_id res⟩
  rw [startEq]
  refine full.widen ?_
  have paid := Nat.mul_le_mul_right ((perRound R T).eval w.length)
    (show (IteratedGenerator.split w).1 ≤ w.length by omega)
  simp only [clock, eval_add, eval_mul, eval_C, eval_X, res]
  omega

end

end IteratedOracle

private theorem precompose_traced (front : Generator) (back : Machine)
    (T : Polynomial Nat) (O : List Bool → Bool)
    {out : List Bool → List Bool} {tr : List Bool → List (List Bool)}
    (hback : ∀ w, ∃ c, TraceWithin (back.step O) back.queryAt
        (initList back.base ((front.generate w).map back.inputAlphabet.symm)) c
        (T.eval (front.generate w).length) (tr (front.generate w)) ∧
      c.l = none ∧ (c.stk back.base.k₁).map back.outputAlphabet = out (front.generate w)) :
    TracedComputesIn
      (BitOraclePrecompose.machine front.machine (Equiv.cast front.inputBool)
        (Equiv.cast front.outputBool) back) O
      (front.clock + T.comp (RawSATBatch.generatorSize front) +
        C 2 * RawSATBatch.generatorSize front + C 4)
      (fun w => out (front.generate w)) (fun w => tr (front.generate w)) := by
  intro w
  let tf := RawSATBatch.timedGenerator front
  obtain ⟨c, ran, halt, hout⟩ := hback w
  have comb := BitOraclePrecompose.precompose_trace (A := tf.tm) (B := back) (oracle := O)
    (input := tf.inputAlphabet) (output := tf.outputAlphabet)
    (w.map tf.inputAlphabet.symm) (front.generate w) c halt
    (tf.time.eval w.length) (T.eval (front.generate w).length) (tr (front.generate w))
    (tf.outputsFun w) ran
  have mlen : (front.generate w).length ≤ (RawSATBatch.generatorSize front).eval w.length :=
    BitMachineCompose.output_length tf w
  have tlen : T.eval (front.generate w).length ≤
      T.eval ((RawSATBatch.generatorSize front).eval w.length) :=
    RawSATBatch.nat_polynomial_eval_monotone T mlen
  refine ⟨BitOraclePrecompose.finished tf.tm back c, comb.widen ?_, rfl, ?_⟩
  · simp only [eval_add, eval_mul, eval_comp, eval_C]
    change front.clock.eval w.length + T.eval (front.generate w).length +
      2 * (front.generate w).length + 4 ≤ _
    omega
  · have read := BitOraclePrecompose.second_stack (A := tf.tm) (B := back) c back.base.k₁
    change ((BitOraclePrecompose.secondImage tf.tm back c).stk (.inr (some back.base.k₁))).map
      back.outputAlphabet = _
    rwa [read]

private def unpackFrame (u : List Bool) : List Bool × List Bool :=
  let n := (BitEmit.indexOnes.apply false u).length
  let rest := BitStream.untag.apply false u
  (rest.take n, rest.drop n)

private theorem unpackFrame_eq (a b : List Bool) : unpackFrame (frame a b) = (a, b) := by
  unfold unpackFrame frame
  rw [List.append_assoc, BitEmit.first_ones, BitEmit.drop_index, List.length_replicate]
  dsimp only
  rw [List.take_left, List.drop_append_length]

private theorem unpackFrame_writes {X : Type} {t f : X → List Bool} (hf : Writes t f) :
    Writes t (fun x => (unpackFrame (f x)).1) ∧ Writes t (fun x => (unpackFrame (f x)).2) := by
  have hn := hf.ones
  have rest := hf.map (BitEmit.stream BitStream.untag false)
  exact ⟨rest.take hn, rest.drop hn⟩

private def padState (cap : Nat) (st : List Bool) : List Bool :=
  frame st (List.replicate (2 * (cap - st.length)) true)

private theorem padState_length {cap : Nat} {st : List Bool} (h : st.length ≤ cap) :
    (padState cap st).length = 2 * cap + 1 := by
  simp only [padState, frame, List.length_append, ThresholdEncoding.unary_length,
    List.length_replicate]
  omega

/-- Compile any uniformly clocked multi-round batch oracle protocol into a
single finite `BitOracleTime.Machine` with a uniform polynomial clock. -/
theorem compile_machine {A State : Type} {s : A → List Bool} {P : Protocol A State}
    (hP : P.Clocked s) :
    ∃ (M : Machine) (clock : Polynomial Nat), P.Simulates M clock s := by
  obtain ⟨enc, cap, hRounds, hCap, hInit, hBdd, hBatch, hStep, hFin⟩ := hP
  let bodyOf := fun (a : A) (st : State) => frame (s a) (padState (cap a) (enc a st))
  have bodyLen (O : List Bool → Bool) (a : A) (i : Nat) (hi : i ≤ P.rounds a) :
      (bodyOf a (P.run O a i)).length = 2 * (s a).length + 1 + (2 * cap a + 1) := by
    simp only [bodyOf, frame, List.length_append, ThresholdEncoding.unary_length,
      padState_length (hBdd O a i hi)]
    omega
  -- 1. Build `initWrapGen` mapping `frame x [] ↦ unary (r x) ++ frame (body0 x) []`.
  obtain ⟨rawR, hrawR⟩ := hRounds
  have hBody0 : Writes s (fun a => bodyOf a (P.init a)) :=
    (Writes.input s).pair (hInit.pair ((Counts.constant s 2).mul (hCap.sub hInit.length)))
  obtain ⟨rawInit, hrawInit⟩ := hBody0
  have hInitGen : Writes id (fun x : List Bool =>
      ThresholdEncoding.unary (rawR.generate x).length ++ frame (rawInit.generate x) []) :=
    (Writes.from_function ⟨rawR, rfl⟩ id).length.unary.append
      ((Writes.from_function ⟨rawInit, rfl⟩ id).pair (Writes.fixed id []))
  obtain ⟨initWrapGen, hInitWrap⟩ :=
    (unpackFrame_writes (Writes.input id)).1.map hInitGen.computes
  -- 2. Build `batchGen` accepting `frame (bodyOf a st) []`.
  have hBatchIn : Writes
      (fun z : P.RoundDomain => frame (bodyOf z.val.1 z.val.2.2) [])
      (fun z => frame (s z.val.1) (enc z.val.1 z.val.2.2)) := by
    have b := (TodaExistential.Timed.read_frame
      (w := fun z : P.RoundDomain => bodyOf z.val.1 z.val.2.2)
      (r := fun _ => []) (Writes.input _)).1
    obtain ⟨sa, pad⟩ := TodaExistential.Timed.read_frame
      (w := fun z : P.RoundDomain => s z.val.1)
      (r := fun z => padState (cap z.val.1) (enc z.val.1 z.val.2.2)) b
    have st := (TodaExistential.Timed.read_frame
      (w := fun z : P.RoundDomain => enc z.val.1 z.val.2.2)
      (r := fun z => List.replicate (2 * (cap z.val.1 - (enc z.val.1 z.val.2.2).length)) true)
      pad).1
    exact sa.pair st
  obtain ⟨batchGen, hBatchGen⟩ := hBatchIn.after hBatch
  -- 3. Build `rawStep` on `frame (bodyOf a st) replies ↦ bodyOf a (step a st replies)`.
  have hRawStep : Writes
      (fun z : P.StepDomain => frame (bodyOf z.val.1 z.val.2.2.1) z.val.2.2.2)
      (fun z => bodyOf z.val.1 (P.step z.val.1 z.val.2.2.1 z.val.2.2.2)) := by
    obtain ⟨b, rep⟩ := TodaExistential.Timed.read_frame
      (w := fun z : P.StepDomain => bodyOf z.val.1 z.val.2.2.1)
      (r := fun z => z.val.2.2.2) (Writes.input _)
    obtain ⟨sa, pad⟩ := TodaExistential.Timed.read_frame
      (w := fun z : P.StepDomain => s z.val.1)
      (r := fun z => padState (cap z.val.1) (enc z.val.1 z.val.2.2.1)) b
    have st := (TodaExistential.Timed.read_frame
      (w := fun z : P.StepDomain => enc z.val.1 z.val.2.2.1)
      (r := fun z => List.replicate (2 * (cap z.val.1 - (enc z.val.1 z.val.2.2.1).length)) true)
      pad).1
    have nxt := (sa.pair st).pair rep |>.after hStep
    have hc := hCap.pull (fun z : P.StepDomain => z.val.1) sa
    exact sa.pair (nxt.pair ((Counts.constant _ 2).mul (hc.sub nxt.length)))
  obtain ⟨rawStep, hRawStepGen⟩ := hRawStep
  -- Total length-preserving `stepGen` on all `List Bool`.
  obtain ⟨stepGen, hStepGen⟩ : ∃ G : Generator, ∀ u : List Bool,
      let p := unpackFrame u
      G.generate u = frame ((rawStep.generate (frame p.1 p.2)).take p.1.length) [] := by
    obtain ⟨p1, p2⟩ := unpackFrame_writes (Writes.input id)
    have nxt := (p1.pair p2).map (show Computes rawStep.generate from ⟨rawStep, rfl⟩)
    exact (nxt.take p1.length).pair (Writes.fixed id [])
  -- 4. One-round oracle machine `R`.
  let R : Machine := BitOracleAppendInput.machine (RawSATBatch.replyMachine batchGen)
    stepGen.machine batchGen.inputBool rfl stepGen.inputBool (Equiv.cast stepGen.outputBool)
  let T_R : Polynomial Nat := RawSATBatch.replyTime batchGen +
    stepGen.clock.comp (X + RawSATBatch.generatorSize batchGen) +
    C 4 * X + C 2 * RawSATBatch.generatorSize batchGen + C 11
  let roundOut (O : List Bool → Bool) (w : List Bool) : List Bool :=
    stepGen.generate (w ++ RawSATBatch.repliesWith O batchGen w)
  have hR_spec (O : List Bool → Bool) :
      ∃ tr, TracedComputesIn R O T_R (roundOut O) tr ∧
        ∀ w words, RawSATBatch.readFrameWords (batchGen.generate w) = some words → tr w = words := by
    obtain ⟨tr, htr, hwords⟩ := RawSATBatch.trace_replies batchGen O
    have rsize (bits : List Bool) :
        (RawSATBatch.repliesWith O batchGen bits).length ≤
          (RawSATBatch.generatorSize batchGen).eval bits.length :=
      (RawSATBatch.frame_output_length O (batchGen.generate bits)).trans
        (BitMachineCompose.output_length (RawSATBatch.timedGenerator batchGen) bits)
    have hrun := BitOracleAppendInput.polynomial_append_input_trace
      (RawSATBatch.replyMachine batchGen) O (RawSATBatch.replyTime batchGen)
      (RawSATBatch.generatorSize batchGen) htr rsize
      batchGen.inputBool rfl rfl rfl (RawSATBatch.timedGenerator stepGen) stepGen.inputBool rfl
    exact ⟨tr, hrun, hwords⟩
  let Inv (w : List Bool) : Prop := ∃ b, w = frame b []
  have hInv (O : List Bool → Bool) (w : List Bool) (hw : Inv w) :
      Inv (roundOut O w) ∧ (roundOut O w).length ≤ w.length := by
    obtain ⟨b, rfl⟩ := hw
    have happ : frame b [] ++ RawSATBatch.repliesWith O batchGen (frame b []) =
        frame b (RawSATBatch.repliesWith O batchGen (frame b [])) := by simp [frame]
    have heq : roundOut O (frame b []) =
        frame ((rawStep.generate (frame b (RawSATBatch.repliesWith O batchGen (frame b [])))).take
          b.length) [] := by
      dsimp only [roundOut]
      rw [happ, hStepGen, unpackFrame_eq]
    refine ⟨⟨_, heq⟩, ?_⟩
    rw [heq]
    simp only [frame, List.length_append, ThresholdEncoding.unary_length, List.length_take,
      List.length_nil, Nat.add_zero]
    have := Nat.min_le_right
      (rawStep.generate (frame b (RawSATBatch.repliesWith O batchGen (frame b [])))).length b.length
    omega
  -- 5. Loop + init precompose `core`.
  let loop := IteratedOracle.machine R
  let T_loop := IteratedOracle.clock R T_R
  let core := BitOraclePrecompose.machine initWrapGen.machine
    (Equiv.cast initWrapGen.inputBool) (Equiv.cast initWrapGen.outputBool) loop
  let T_core := initWrapGen.clock + T_loop.comp (RawSATBatch.generatorSize initWrapGen) +
    C 2 * RawSATBatch.generatorSize initWrapGen + C 4
  let coreOut (O : List Bool → Bool) (fx : List Bool) : List Bool :=
    let p := IteratedGenerator.split (initWrapGen.generate fx)
    (roundOut O)^[p.1] p.2
  -- 6. Build `finishGen` taking `frame x (frame (bodyOf a st) []) ↦ [finish a st]`.
  obtain ⟨finishGen, hFinGen⟩ : ∃ G : Generator,
      ∀ z : P.FinalDomain, G.generate (frame (s z.val.1) (frame (bodyOf z.val.1 z.val.2) [])) =
        [P.finish z.val.1 z.val.2] := by
    have hIn : Writes
        (fun z : P.FinalDomain => frame (s z.val.1) (frame (bodyOf z.val.1 z.val.2) []))
        (fun z => frame (s z.val.1) (enc z.val.1 z.val.2)) := by
      have outer := (TodaExistential.Timed.read_frame
        (w := fun z : P.FinalDomain => s z.val.1)
        (r := fun z => frame (bodyOf z.val.1 z.val.2) []) (Writes.input _)).2
      have b := (TodaExistential.Timed.read_frame
        (w := fun z : P.FinalDomain => bodyOf z.val.1 z.val.2)
        (r := fun _ => []) outer).1
      obtain ⟨sa, pad⟩ := TodaExistential.Timed.read_frame
        (w := fun z : P.FinalDomain => s z.val.1)
        (r := fun z => padState (cap z.val.1) (enc z.val.1 z.val.2)) b
      have st := (TodaExistential.Timed.read_frame
        (w := fun z : P.FinalDomain => enc z.val.1 z.val.2)
        (r := fun z => List.replicate (2 * (cap z.val.1 - (enc z.val.1 z.val.2).length)) true)
        pad).1
      exact sa.pair st
    exact hIn.after hFin
  -- 7. Append `core` output to framed input, run `finishGen`, prepend `makeHeaderGen`.
  let mid := BitOracleAppendInput.machine core finishGen.machine
    initWrapGen.inputBool rfl finishGen.inputBool (Equiv.cast finishGen.outputBool)
  let T_mid := T_core + finishGen.clock.comp (X + RawSATBatch.generatorSize initWrapGen) +
    C 4 * X + C 2 * RawSATBatch.generatorSize initWrapGen + C 11
  obtain ⟨hdrGen, hHdr⟩ : ∃ G : Generator, ∀ x : List Bool, G.generate x = frame x [] :=
    (Writes.input id).pair (Writes.fixed id [])
  let M := BitOraclePrecompose.machine hdrGen.machine
    (Equiv.cast hdrGen.inputBool) (Equiv.cast hdrGen.outputBool) mid
  let T_M := hdrGen.clock + T_mid.comp (RawSATBatch.generatorSize hdrGen) +
    C 2 * RawSATBatch.generatorSize hdrGen + C 4
  refine ⟨M, T_M, fun O => ?_⟩
  obtain ⟨tr, htr, hwords⟩ := hR_spec O
  have hIterLen (k : Nat) (w : List Bool) (hw : Inv w) :
      ((roundOut O)^[k] w).length ≤ w.length := by
    induction k generalizing w with
    | zero => exact le_rfl
    | succ k ih =>
      obtain ⟨hw', hl⟩ := hInv O w hw
      rw [Function.iterate_succ_apply]
      exact (ih _ hw').trans hl
  have hCoreRun : TracedComputesIn core O T_core (coreOut O)
      (fun fx => let p := IteratedGenerator.split (initWrapGen.generate fx)
        IteratedOracle.iterTrace (roundOut O) tr p.2 p.1) := by
    refine precompose_traced initWrapGen loop T_loop O
      (out := fun u => (roundOut O)^[(IteratedGenerator.split u).1] (IteratedGenerator.split u).2)
      (tr := fun u => IteratedOracle.iterTrace (roundOut O) tr
        (IteratedGenerator.split u).2 (IteratedGenerator.split u).1) fun fx => ?_
    have hiw : Inv (IteratedGenerator.split (initWrapGen.generate fx)).2 := by
      have e : initWrapGen.generate fx =
          ThresholdEncoding.unary (rawR.generate (unpackFrame fx).1).length ++
          frame (rawInit.generate (unpackFrame fx).1) [] := hInitWrap fx
      rw [e, IteratedGenerator.split_unary]
      exact ⟨_, rfl⟩
    exact IteratedOracle.run R O T_R htr Inv (hInv O) (initWrapGen.generate fx) hiw
  have hCoreSize (fx : List Bool) :
      (coreOut O fx).length ≤ (RawSATBatch.generatorSize initWrapGen).eval fx.length := by
    have e : initWrapGen.generate fx =
        ThresholdEncoding.unary (rawR.generate (unpackFrame fx).1).length ++
        frame (rawInit.generate (unpackFrame fx).1) [] := hInitWrap fx
    have hiw : Inv (IteratedGenerator.split (initWrapGen.generate fx)).2 := by
      rw [e, IteratedGenerator.split_unary]; exact ⟨_, rfl⟩
    have h1 := hIterLen (IteratedGenerator.split (initWrapGen.generate fx)).1 _ hiw
    have h2 := IteratedGenerator.split_length (initWrapGen.generate fx)
    have h3 : (initWrapGen.generate fx).length ≤
        (RawSATBatch.generatorSize initWrapGen).eval fx.length :=
      BitMachineCompose.output_length (RawSATBatch.timedGenerator initWrapGen) fx
    change ((roundOut O)^[(IteratedGenerator.split (initWrapGen.generate fx)).1]
      (IteratedGenerator.split (initWrapGen.generate fx)).2).length ≤ _
    omega
  have hMidRun := BitOracleAppendInput.polynomial_append_input_trace core O T_core
    (RawSATBatch.generatorSize initWrapGen) hCoreRun hCoreSize
    initWrapGen.inputBool rfl rfl rfl (RawSATBatch.timedGenerator finishGen)
    finishGen.inputBool rfl
  have hMRun : TracedComputesIn M O T_M
      (fun w => finishGen.generate (hdrGen.generate w ++ coreOut O (hdrGen.generate w)))
      (fun w => IteratedOracle.iterTrace (roundOut O) tr
        (IteratedGenerator.split (initWrapGen.generate (hdrGen.generate w))).2
        (IteratedGenerator.split (initWrapGen.generate (hdrGen.generate w))).1) :=
    precompose_traced hdrGen mid T_mid O
      (out := fun bits => finishGen.generate (bits ++ coreOut O bits))
      (tr := fun fx => IteratedOracle.iterTrace (roundOut O) tr
        (IteratedGenerator.split (initWrapGen.generate fx)).2
        (IteratedGenerator.split (initWrapGen.generate fx)).1)
      (fun w => hMidRun (hdrGen.generate w))
  refine ⟨_, _, hMRun, fun a => ?_⟩
  have hstep_sim (i : Nat) (hi : i ≤ P.rounds a) :
      (roundOut O)^[i] (frame (bodyOf a (P.init a)) []) = frame (bodyOf a (P.run O a i)) [] ∧
      IteratedOracle.iterTrace (roundOut O) tr (frame (bodyOf a (P.init a)) []) i =
        ((List.range i).map (P.roundBatch O a)).flatten := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      have hilt : i < P.rounds a := hi
      obtain ⟨hst, htr'⟩ := ih (Nat.le_of_lt hilt)
      let st := P.run O a i
      let zd : P.RoundDomain := ⟨(a, i, st), hilt, O, rfl⟩
      have hb : batchGen.generate (frame (bodyOf a st) []) =
          RawSATBatch.frameWords (P.batch a st) := by
        simpa [zd] using hBatchGen zd
      have hrf : RawSATBatch.readFrameWords (batchGen.generate (frame (bodyOf a st) [])) =
          some (P.batch a st) := by
        rw [hb, RawSATBatch.read_frame_words]
      have htr_i : tr (frame (bodyOf a st) []) = P.batch a st := hwords _ _ hrf
      have hrep : RawSATBatch.repliesWith O batchGen (frame (bodyOf a st) []) =
          (P.batch a st).map O := by
        simp [RawSATBatch.repliesWith, RawSATBatchOracleTM.frameOutput, hrf]
      let zs : P.StepDomain := ⟨(a, i, st, (P.batch a st).map O), hilt, O, rfl, rfl⟩
      have hst_next : rawStep.generate (frame (bodyOf a st) ((P.batch a st).map O)) =
          bodyOf a (P.step a st ((P.batch a st).map O)) := by
        simpa [zs] using hRawStepGen zs
      have hsame_len : (bodyOf a (P.step a st ((P.batch a st).map O))).length =
          (bodyOf a st).length := by
        exact (bodyLen O a (i + 1) hi).trans (bodyLen O a i hilt.le).symm
      constructor
      · rw [Function.iterate_succ_apply', hst]
        show stepGen.generate (frame (bodyOf a st) [] ++
          RawSATBatch.repliesWith O batchGen (frame (bodyOf a st) [])) = _
        have happ : frame (bodyOf a st) [] ++
            RawSATBatch.repliesWith O batchGen (frame (bodyOf a st) []) =
            frame (bodyOf a st) ((P.batch a st).map O) := by
          rw [hrep]; simp [frame]
        rw [happ, hStepGen, unpackFrame_eq, hst_next]
        simp only [← hsame_len, List.take_length]
        rfl
      · simp only [IteratedOracle.iterTrace, hst, htr', htr_i, List.range_succ, List.map_append,
          List.map_singleton, List.flatten_append, List.flatten_singleton, Protocol.roundBatch, st]
  have hinit_a : initWrapGen.generate (hdrGen.generate (s a)) =
      ThresholdEncoding.unary (P.rounds a) ++ frame (bodyOf a (P.init a)) [] := by
    rw [hHdr]
    refine (hInitWrap (frame (s a) [])).trans ?_
    simp only [id_eq, unpackFrame_eq, hrawR, List.length_replicate, hrawInit]
  obtain ⟨hfin_st, hfin_tr⟩ := hstep_sim (P.rounds a) le_rfl
  constructor
  · rw [hinit_a, IteratedGenerator.split_unary]
    exact hfin_tr
  · dsimp only [coreOut]
    rw [hinit_a, IteratedGenerator.split_unary, hfin_st, hHdr]
    have happ : frame (s a) [] ++ frame (bodyOf a (P.run O a (P.rounds a))) [] =
        frame (s a) (frame (bodyOf a (P.run O a (P.rounds a))) []) := by simp [frame]
    rw [happ]
    exact hFinGen ⟨(a, P.run O a (P.rounds a)), O, rfl⟩

end NPOracle.MultiRoundSim
