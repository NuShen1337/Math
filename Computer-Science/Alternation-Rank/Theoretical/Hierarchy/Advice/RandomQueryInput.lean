import Theoretical.Hierarchy.Advice.RandomQuerySchedule
import Theoretical.Machines.SAT.RawSATBatchTimedReply

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

open ThresholdEncoding BitMachineCompose

def parsing (src : List Bool) (n : Nat) :=
  config G p q (.inl .header) (banks G (fun _ => []) src (List.replicate n true) [] [] (seed n) (seed 0))

def genCfg (src : List Bool) (n : Nat) (c : G.machine.Cfg) : Cfg G p q :=
  ⟨some (c.l.elim (.inl .gather) (fun l => .inr (.inl l))), .inl c.var,
    banks G c.stk src [] [] [] (pool n n 0) (seed 0)⟩

def loading (src rev bits : List Bool) (n : Nat) :=
  config G p q (.inl .load) (banks G (initList G.machine (bits.map (cast G.inputBool.symm))).stk
    src rev [] [] (pool n n 0) (seed 0))

private theorem initial (bits : List Bool) :
    initList (machine G p q) bits = parsing G p q bits 0 := by
  refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
  funext k
  rcases k with k|(a|⟨b,(u|s)⟩)
  · rfl
  · cases a <;> rfl
  · cases b <;> cases u <;> rfl
  · cases b <;> rfl

local macro "input_step" gg:ident : tactic =>
  `(tactic| simp [machine,FinTM2.step,TM2.step,instructions,parsing,startLeft,genCfg,loading,body,config,banks,
      jump,pop,takeBit,readReg,bit,port,wordTape,countTape,sched,TM2.stepAux,Function.update,seed,
      pool,UnaryScheduleTM.bank,List.replicate_succ,init_at] <;>
    congr 2 <;> funext k <;> rcases k with k|(a|⟨b,(u|((s|s)|i))⟩) <;>
      first
      | rfl
      | cases a <;> rfl
      | cases b <;> cases s <;> rfl
      | cases b <;> cases u <;> first | rfl | simp [Function.update,banks,seed,List.replicate_succ]
      | (have hi : i = 0 := by omega
         subst i; cases b <;> first | rfl | simp [Function.update,banks,pool,UnaryScheduleTM.bank,List.replicate_succ])
      | (by_cases h : k = ($gg).machine.k₀
         · subst k; simp [banks,Function.update,init_at]
         · simp [banks,Function.update,h,init_else _ _ h]))

private theorem header (src : List Bool) (n j : Nat) :
    RunsIn G p q (parsing G p q (List.replicate n true ++ false :: src) j)
      (startLeft G p q src (false :: List.replicate (j+n) true) (j+n)) (n+1) := by
  induction n generalizing j with
  | zero => apply one; input_step G
  | succ n ih =>
    have step : (machine G p q).step (parsing G p q (true::(List.replicate n true ++ false :: src)) j) =
        some (parsing G p q (List.replicate n true ++ false :: src) (j+1)) := by input_step G
    rw [List.replicate_succ,List.cons_append,show j+(n+1) = j+1+n by omega]
    exact widen G p q (follow G p q (one G p q step) (ih _)) (by omega)

private theorem read_body (bits src rev : List Bool) (n : Nat) :
    RunsIn G p q (body G p q (bits ++ src) rev n bits.length)
      (loading G p q src (bits.reverse ++ rev) [] n) (bits.length+1) := by
  induction bits generalizing rev with
  | nil => apply one; input_step G
  | cons b bits ih =>
    have step : (machine G p q).step (body G p q (b :: (bits ++ src)) rev n (bits.length+1)) =
        some (body G p q (bits ++ src) (b :: rev) n bits.length) := by input_step G
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.length_cons]
    exact widen G p q (follow G p q (one G p q step) (ih _)) (by omega)

private theorem load (rev src bits : List Bool) (n : Nat) :
    RunsIn G p q (loading G p q src rev bits n)
      (genCfg G p q src n (initList G.machine ((rev.reverse ++ bits).map (cast G.inputBool.symm))))
      (rev.length+1) := by
  induction rev generalizing bits with
  | nil => apply one; input_step G
  | cons b rev ih =>
    have step : (machine G p q).step (loading G p q src (b::rev) bits n) =
        some (loading G p q src rev (b::bits) n) := by input_step G
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact widen G p q (follow G p q (one G p q step) (ih _)) (by omega)

theorem input_run (word : List Bool) (tape : Transcript (p.eval word.length)) (rest : List Bool) :
    let n := word.length
    let data := beforeInput word tape
    RunsIn G p q (initList (machine G p q) (data ++ rest))
      (genCfg G p q rest n (initList G.machine (data.map (cast G.inputBool.symm))))
      (n+1 + (UnaryScheduleTM.timeBound (first p)).eval n + (n+p.eval n+1) + (data.length+1)) := by
  let n := word.length
  let data := beforeInput word tape
  let back := word ++ List.ofFn tape
  let rev := false :: List.replicate n true
  have front := header G p q (back ++ rest) n 0
  rw [Nat.zero_add] at front
  have leftRun := first_schedule G p q (back ++ rest) rev n
  have take := read_body G p q back rest rev n
  have size : back.length = n+p.eval n := by simp [back,n]
  have merge : back.reverse ++ rev = data.reverse := by
    simp [back,rev,data,beforeInput,frame,unary,n,List.append_assoc]
  rw [size,merge] at take
  have last := load G p q data.reverse rest [] n
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at last
  have shape : data ++ rest = List.replicate n true ++ false :: (back ++ rest) := by
    simp [data,beforeInput,frame,unary,back,n,List.append_assoc]
  dsimp only
  rw [initial,shape]
  exact follow G p q (follow G p q (follow G p q front leftRun) take) last

end

end NPOracle.RandomQuery
