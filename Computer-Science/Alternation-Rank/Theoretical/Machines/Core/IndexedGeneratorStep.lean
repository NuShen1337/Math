import Theoretical.Machines.Core.IndexedGeneratorModel
import Theoretical.Machines.BitOracle.BitMachineComposeBridge
import Theoretical.Machines.Core.UnaryScheduleTM

namespace NPOracle.IndexedGenerator

open Turing StateTransition Polynomial SATQueryCertificate BitMachineCompose

noncomputable section

variable (G : Generator) (p : Polynomial Nat)

abbrev Runs (a b : Cfg G p) (n : Nat) :=
  Nonempty (EvalsToInTime (machine G p).step a (some b) n)

theorem one {a b : Cfg G p} (h : (machine G p).step a = some b) : Runs G p a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow {a b c : Cfg G p} {m n : Nat} (h : Runs G p a b m) (j : Runs G p b c n) :
    Runs G p a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G p).step m n _ _ _ h j⟩

theorem widen {a b : Cfg G p} {m n : Nat} (h : Runs G p a b m) (le : m ≤ n) :
    Runs G p a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans le⟩⟩

def bank (n m : Nat) (work : Work G) (src scratch rev out : List Bool) : Tapes G
  | .inl k => work k
  | .inr (.inl .scratch) => scratch
  | .inr (.inl .collected) => rev
  | .inr (.inl .result) => out
  | .inr (.inr k) => UnaryScheduleTM.bank src [] n false 0 (fun _ => m) k

def stage (n m : Nat) (label : Control) (src scratch rev out : List Bool) : Cfg G p :=
  ⟨some (.inl label), .inr none, bank G n m (fun _ => []) src scratch rev out⟩

def last (n : Nat) (src out : List Bool) : Cfg G p :=
  ⟨none, .inr none, bank G n 0 (fun _ => []) src [] [] out⟩

def input (bits : List Bool) := initList G.machine (bits.map (cast G.inputBool.symm))
def output (bits : List Bool) := haltList G.machine (bits.map (cast G.outputBool.symm))

def loading (n m : Nat) (bits scratch rev : List Bool) : Cfg G p :=
  ⟨some (.inl .restore), .inr none, bank G n m (input G bits).stk bits scratch rev []⟩

def working (n m : Nat) (bits rev : List Bool) (c : G.machine.Cfg) : Cfg G p :=
  ⟨some (c.l.elim (.inl .drain) (fun l => .inr (.inl l))), .inl c.var,
    bank G n m c.stk (true :: bits) [] rev []⟩

def draining (n m : Nat) (bits rev out : List Bool) (r : Reg G) : Cfg G p :=
  ⟨some (.inl .drain), r, bank G n m (output G out).stk (true :: bits) [] rev []⟩

variable (n m : Nat)

local macro "advance" gg:ident : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, instructions, control, jump, bit, present, saved,
      TM2.stepAux, stage, last, working, loading, draining, input, output, bank, aux, source, sched,
      counter, UnaryScheduleTM.bank, List.replicate_succ, Function.update, init_at, halt_at] <;>
    congr 2 <;> funext k <;> rcases k with k | (a | (u | ((b | s) | i))) <;>
    first
    | rfl
    | cases a <;> rfl
    | cases u <;> rfl
    | cases b <;> rfl
    | cases s <;> rfl
    | (have hi : i = 0 := Fin.eq_zero _
       subst i
       first | rfl | simp [bank, UnaryScheduleTM.bank, List.replicate_succ, Function.update])
    | (by_cases e : k = ($gg).machine.k₀
       · subst k; simp [bank, Function.update, init_at]
       · simp [bank, Function.update, e, init_else _ _ e])
    | (by_cases e : k = ($gg).machine.k₁
       · subst k; simp [bank, Function.update, halt_at]
       · simp [bank, Function.update, e, halt_else _ _ e]))

theorem start_step (word : List Bool) : Runs G p (stage G p n m .start word [] [] [])
    (stage G p n m .next (false :: word) [] [] []) 1 := by
  apply one
  advance G

theorem next_step (src rev : List Bool) : Runs G p (stage G p n (m + 1) .next src [] rev [])
    (stage G p n m .copy src [] rev []) 1 := by
  apply one
  advance G

theorem copy (src scratch rev : List Bool) : Runs G p (stage G p n m .copy src scratch rev [])
    (loading G p n m [] (src.reverse ++ scratch) rev) (src.length + 1) := by
  induction src generalizing scratch with
  | nil => apply one; advance G
  | cons b src ih =>
    have step : (machine G p).step (stage G p n m .copy (b :: src) scratch rev []) =
        some (stage G p n m .copy src (b :: scratch) rev []) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G p (follow G p (one G p step) (ih _)) (by omega)

theorem restore (bits scratch rev : List Bool) : Runs G p (loading G p n m bits scratch rev)
    (working G p n m (scratch.reverse ++ bits) rev (input G (scratch.reverse ++ bits))) (scratch.length + 1) := by
  induction scratch generalizing bits with
  | nil => apply one; advance G
  | cons b scratch ih =>
    have step : (machine G p).step (loading G p n m bits (b :: scratch) rev) =
        some (loading G p n m (b :: bits) scratch rev) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G p (follow G p (one G p step) (ih _)) (by omega)

theorem drain (bits rev out : List Bool) (r : Reg G) : Runs G p (draining G p n m bits rev out r)
    (stage G p n m .next (true :: bits) [] (out.reverse ++ rev) []) (out.length + 1) := by
  induction out generalizing rev r with
  | nil => apply one; advance G
  | cons b out ih =>
    have step : (machine G p).step (draining G p n m bits rev (b :: out) r) =
        some (draining G p n m bits (b :: rev) out (.inr none)) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G p (follow G p (one G p step) (ih _ _)) (by omega)

theorem done_step (src rev : List Bool) : Runs G p (stage G p n 0 .next src [] rev [])
    (stage G p n 0 .finish src [] rev []) 1 := by
  apply one
  advance G

theorem finish (src rev out : List Bool) : Runs G p (stage G p n 0 .finish src [] rev out)
    (last G p n src (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => apply one; advance G
  | cons b rev ih =>
    have step : (machine G p).step (stage G p n 0 .finish src [] (b :: rev) out) =
        some (stage G p n 0 .finish src [] rev (b :: out)) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G p (follow G p (one G p step) (ih _)) (by omega)

end

end NPOracle.IndexedGenerator
