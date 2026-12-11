import Theoretical.Rank.RankBranchMachine

namespace NPOracle.NondeterministicTime.Branch

open Turing StateTransition TodaExistential.Timed Segment

variable (A B : Verifier)

open BitMachineCompose (init_at init_else)
attribute [local instance] FinTM2.kDecidableEq

def bank (t : Work A) (u : Work B) : Tapes A B
  | .inl k => t k
  | .inr k => u k

def enter (c : A.tm.Cfg) : Cfg A B :=
  ⟨some (c.l.elim (.inr (.inr .guess)) .inl),.inl c.var,bank A B c.stk (fun _ => [])⟩

def check (t : Work A) (c : B.tm.Cfg) : Cfg A B :=
  ⟨some (c.l.elim (.inr (.inr .report)) (fun l => .inr (.inl l))),
    .inr (.inl c.var),bank A B t c.stk⟩

def source (t : Work A) (xs : List Bool) :=
  Function.update t A.tm.k₁ (xs.map A.output.symm)

def dest (xs : List Bool) := (initList A.tm (xs.map A.input.symm)).stk

def stage (t : Work A) (c : Control) (xs ys : List Bool) : Cfg A B :=
  ⟨some (.inr (.inr c)),.inl A.tm.initialState,bank A B (source A t xs) (dest B ys)⟩

variable (t : Work A) (xs ys : List Bool)

theorem pop (u : Work B) (b : Bool) :
    Function.update (bank A B (source A t (b::xs)) u) (.inl A.tm.k₁)
      ((source A t (b::xs)) A.tm.k₁).tail = bank A B (source A t xs) u := by
  funext k
  rcases k with j|j
  · by_cases h : j = A.tm.k₁
    · subst j; simp [bank,source]
    · simp [Function.update,h,bank,source]
  · rfl

theorem push (b : Bool) :
    Function.update (bank A B t (dest B ys)) (.inr B.tm.k₀)
      (B.input.symm b :: dest B ys B.tm.k₀) = bank A B t (dest B (b::ys)) := by
  funext k
  rcases k with j|j
  · rfl
  · by_cases h : j = B.tm.k₀
    · subst j; simp [bank,dest,init_at]
    · simp [Function.update,h,bank,dest,init_else _ _ h]

theorem head (b : Bool) :
    ((source A t (b::xs)) A.tm.k₁).head?.map A.output = some b := by
  simp [source]

theorem action (c : Control) (i : Bool) :
    (machine A B).step i (stage A B t c xs ys) =
      some (TM2.stepAux (control A B i c) (.inl A.tm.initialState)
        (bank A B (source A t xs) (dest B ys))) := rfl

theorem guess (i : Bool) : (machine A B).step i (stage A B t .guess (true::xs) ys) =
    some (stage A B t .guess xs (i::ys)) := by
  rw [action]
  simp only [control,TM2.stepAux,bank,next]
  erw [pop,head]
  simp only [bank,digit,Sum.elim_inr]
  erw [push]
  rfl

theorem switch : Forced (machine A B) (stage A B t .guess (false::xs) ys)
    (stage A B t .restore xs ys) 1 := by
  apply Forced.one false
  intro i
  change Bool at i
  rw [action]
  simp only [control,TM2.stepAux,bank,next]
  erw [pop,head]
  rfl

theorem copy (b : Bool) : Forced (machine A B) (stage A B t .restore (b::xs) ys)
    (stage A B t .restore xs (b::ys)) 1 := by
  apply Forced.one false
  intro i
  change Bool at i
  rw [action]
  simp only [control,TM2.stepAux,bank,next]
  erw [pop,head]
  simp only [bank,digit,Sum.elim_inr]
  erw [push]
  rfl

theorem jump : Forced (machine A B) (stage A B t .restore [] ys)
    (check A B (source A t []) (initList B.tm (ys.map B.input.symm))) 1 := by
  apply Forced.one false
  intro i
  change Bool at i
  rw [action]
  simp only [control,TM2.stepAux,bank]
  have empty : source A t [] A.tm.k₁ = [] := Function.update_self _ _ _
  rw [empty]
  have nop : Function.update (bank A B (source A t []) (dest B ys)) (.inl A.tm.k₁) [] =
      bank A B (source A t []) (dest B ys) := by
    conv => lhs; arg 3; rw [← empty]
    exact Function.update_eq_self _ _
  erw [nop]
  rfl

end NPOracle.NondeterministicTime.Branch
