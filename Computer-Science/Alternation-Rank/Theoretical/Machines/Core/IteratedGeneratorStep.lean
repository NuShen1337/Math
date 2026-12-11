import Theoretical.Machines.Core.IteratedGeneratorModel
import Theoretical.Machines.BitOracle.BitMachineComposeBridge
import Theoretical.Machines.Core.IndexedGeneratorStep

namespace NPOracle.IteratedGenerator

open Turing StateTransition Polynomial SATQueryCertificate BitMachineCompose

noncomputable section

variable (G : Generator)

abbrev Runs (a b : Cfg G) (n : Nat) :=
  Nonempty (EvalsToInTime (machine G).step a (some b) n)

theorem one {a b : Cfg G} (h : (machine G).step a = some b) : Runs G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow {a b c : Cfg G} {m n : Nat} (h : Runs G a b m) (j : Runs G b c n) :
    Runs G a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n _ _ _ h j⟩

theorem widen {a b : Cfg G} {m n : Nat} (h : Runs G a b m) (le : m ≤ n) :
    Runs G a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans le⟩⟩

def bank (m : Nat) (work : Work G) (src rev out : List Bool) : Tapes G
  | .inl k => work k
  | .inr .source => src
  | .inr .counter => List.replicate m true
  | .inr .scratch => rev
  | .inr .result => out

def stage (m : Nat) (label : Control) (src rev out : List Bool) : Cfg G :=
  ⟨some (.inl label), .inr none, bank G m (fun _ => []) src rev out⟩

def last (out : List Bool) : Cfg G :=
  ⟨none, .inr none, bank G 0 (fun _ => []) [] [] out⟩

open IndexedGenerator (input output)

def loading (m : Nat) (bits scratch : List Bool) : Cfg G :=
  ⟨some (.inl .restore), .inr none, bank G m (input G bits).stk [] scratch []⟩

def working (m : Nat) (c : G.machine.Cfg) : Cfg G :=
  ⟨some (c.l.elim (.inl .drain) Sum.inr), .inl c.var, bank G m c.stk [] [] []⟩

def draining (m : Nat) (rev out : List Bool) (r : Reg G) : Cfg G :=
  ⟨some (.inl .drain), r, bank G m (output G out).stk [] rev []⟩

variable (m : Nat)

local macro "advance" gg:ident : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, instructions, control, jump, bit, present, saved,
      TM2.stepAux, stage, last, working, loading, draining, input, output, bank, split,
      List.replicate_succ, Function.update, init_at, halt_at] <;>
    congr 2 <;> funext k <;> rcases k with k | a <;>
    first
    | rfl
    | cases a <;> first | rfl | simp [bank, List.replicate_succ, Function.update]
    | (by_cases e : k = ($gg).machine.k₀
       · subst k; simp [bank, Function.update, init_at]
       · simp [bank, Function.update, e, init_else _ _ e])
    | (by_cases e : k = ($gg).machine.k₁
       · subst k; simp [bank, Function.update, halt_at]
       · simp [bank, Function.update, e, halt_else _ _ e]))

theorem strip (w : List Bool) : Runs G (stage G m .count w [] [])
    (stage G (m + (split w).1) .reverse (split w).2 [] []) ((split w).1 + 1) := by
  induction w generalizing m with
  | nil => apply one; advance G
  | cons b w ih =>
    cases b with
    | false => apply one; advance G
    | true =>
      have step : (machine G).step (stage G m .count (true :: w) [] []) =
          some (stage G (m+1) .count w [] []) := by advance G
      simp only [split, show m + ((split w).1 + 1) = m + 1 + (split w).1 by omega]
      exact widen G (follow G (one G step) (ih (m+1))) (by omega)

theorem reverse (src scratch : List Bool) : Runs G (stage G m .reverse src scratch [])
    (stage G m .next [] (src.reverse ++ scratch) []) (src.length + 1) := by
  induction src generalizing scratch with
  | nil => apply one; advance G
  | cons b src ih =>
    have step : (machine G).step (stage G m .reverse (b :: src) scratch []) =
        some (stage G m .reverse src (b :: scratch) []) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G (follow G (one G step) (ih _)) (by omega)

theorem next_step (rev : List Bool) : Runs G (stage G (m + 1) .next [] rev [])
    (loading G m [] rev) 1 := by
  apply one
  advance G

theorem restore (bits scratch : List Bool) : Runs G (loading G m bits scratch)
    (working G m (input G (scratch.reverse ++ bits))) (scratch.length + 1) := by
  induction scratch generalizing bits with
  | nil => apply one; advance G
  | cons b scratch ih =>
    have step : (machine G).step (loading G m bits (b :: scratch)) =
        some (loading G m (b :: bits) scratch) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G (follow G (one G step) (ih _)) (by omega)

theorem drain (rev out : List Bool) (r : Reg G) : Runs G (draining G m rev out r)
    (stage G m .next [] (out.reverse ++ rev) []) (out.length + 1) := by
  induction out generalizing rev r with
  | nil => apply one; advance G
  | cons b out ih =>
    have step : (machine G).step (draining G m rev (b :: out) r) =
        some (draining G m (b :: rev) out (.inr none)) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G (follow G (one G step) (ih _ _)) (by omega)

theorem done_step (rev : List Bool) : Runs G (stage G 0 .next [] rev [])
    (stage G 0 .finish [] rev []) 1 := by
  apply one
  advance G

theorem finish (rev out : List Bool) : Runs G (stage G 0 .finish [] rev out)
    (last G (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => apply one; advance G
  | cons b rev ih =>
    have step : (machine G).step (stage G 0 .finish [] (b :: rev) out) =
        some (stage G 0 .finish [] rev (b :: out)) := by advance G
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact widen G (follow G (one G step) (ih _)) (by omega)

end

end NPOracle.IteratedGenerator
