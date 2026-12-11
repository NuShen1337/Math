import Theoretical.Machines.BitOracle.BitOracleRepeatInput
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.BitOracleRepeat

open Turing StateTransition BitOracleTime Polynomial

noncomputable section

variable (M : Machine) (p r : Polynomial Nat) (O : List Bool → Bool)

open BitOracleReplay

variable (n m : Nat) (v : List Bool)

def loading (stage : Control) (src front rev bits : List Bool) (w : Nat) : Cfg M p r :=
  config M p r stage (bank M (initial M bits).stk src front rev (pool n w m) v)

def working (src front : List Bool) (w : Nat) (c : M.base.Cfg) : Cfg M p r :=
  ⟨some (c.l.elim (.inl .vote) (fun l => .inr (.inl l))), .inl c.var,
    bank M c.stk src front.reverse [] (pool n w m) v⟩

local macro "load_step" mm:ident : tactic =>
  `(tactic| simp [machine,Machine.step,FinTM2.step,TM2.step,calls,instructions,control,pop,moveTo,
      bit,localReg,TM2.stepAux,ready,working,loading,initial,config,bank,aux,counter,sched,
      pool,UnaryScheduleTM.bank,List.replicate_succ,Function.update,BitMachineCompose.init_at] <;>
    congr 2 <;> funext k <;> rcases k with k | (a | ((u | ((s|s) | i)) | c)) <;>
      first
      | rfl
      | cases a <;> rfl
      | cases c <;> rfl
      | cases u <;> rfl
      | cases s <;> rfl
      | (have hi : i = 0 ∨ i = 1 := by omega
         rcases hi with hi|hi <;> subst i <;> first | rfl | simp [bank,pool,UnaryScheduleTM.bank,List.replicate_succ,Function.update])
      | (by_cases e : k = ($mm).base.k₀
         · subst k; simp [Function.update,bank,BitMachineCompose.init_at]
         · simp [Function.update,bank,e,BitMachineCompose.init_else _ _ e]))

private theorem consume (bits src front rev : List Bool) :
    RunsIn M p r O (loading M p r n m v .coins (bits ++ src) front rev [] bits.length)
      (loading M p r n m v .restore src front (bits.reverse ++ rev) [] 0) (bits.length+1) := by
  induction bits generalizing rev with
  | nil => refine one M p r O ?_ rfl; load_step M
  | cons b bits ih =>
    have step : (machine M p r).step O (loading M p r n m v .coins (b::(bits ++ src)) front rev [] (bits.length+1)) =
        some (loading M p r n m v .coins (bits ++ src) front (b::rev) [] bits.length) := by load_step M
    rw [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact widen M p r O (follow M p r O (one M p r O step) (ih _)) (by omega)

private theorem restore (rev bits src front : List Bool) (w : Nat) :
    RunsIn M p r O (loading M p r n m v .restore src front rev bits w)
      (loading M p r n m v .prepend src front [] (rev.reverse ++ bits) (w+rev.length)) (rev.length+1) := by
  induction rev generalizing bits w with
  | nil => refine one M p r O ?_ rfl; load_step M
  | cons b rev ih =>
    have step : (machine M p r).step O (loading M p r n m v .restore src front (b::rev) bits w) =
        some (loading M p r n m v .restore src front rev (b::bits) (w+1)) := by load_step M
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show w+(rev.length+1) = w+1+rev.length by omega]
    exact widen M p r O (follow M p r O (one M p r O step) (ih _ _)) (by omega)

private theorem prepend (front rev bits src : List Bool) (w : Nat) :
    RunsIn M p r O (loading M p r n m v .prepend src front rev bits w)
      (loading M p r n m v .rebuild src [] (front.reverse ++ rev) (front.reverse ++ bits) w) (front.length+1) := by
  induction front generalizing rev bits with
  | nil => refine one M p r O ?_ rfl; load_step M
  | cons b front ih =>
    have step : (machine M p r).step O (loading M p r n m v .prepend src (b::front) rev bits w) =
        some (loading M p r n m v .prepend src front (b::rev) (b::bits) w) := by load_step M
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact widen M p r O (follow M p r O (one M p r O step) (ih _ _)) (by omega)

private theorem rebuild (rev front bits src : List Bool) (w : Nat) :
    RunsIn M p r O (loading M p r n m v .rebuild src front rev bits w)
      (working M p r n m v src (front.reverse ++ rev) w (initial M bits)) (rev.length+1) := by
  induction rev generalizing front with
  | nil =>
    rw [List.append_nil]
    refine one M p r O ?_ rfl; load_step M
  | cons b rev ih =>
    have step : (machine M p r).step O (loading M p r n m v .rebuild src front (b::rev) bits w) =
        some (loading M p r n m v .rebuild src (b::front) rev bits w) := by load_step M
    have h := ih (b::front)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [List.length_cons]
    exact widen M p r O (follow M p r O (one M p r O step) h) (by omega)

theorem load_copy (front bits src : List Bool) :
    RunsIn M p r O (ready M p r (bits ++ src) front n bits.length (m+1) v)
      (working M p r n m v src front bits.length (initial M (front ++ bits)))
      (2*bits.length + 2*front.length + 5) := by
  have enter : (machine M p r).step O (ready M p r (bits ++ src) front n bits.length (m+1) v) =
      some (loading M p r n m v .coins (bits ++ src) front.reverse [] [] bits.length) := by load_step M
  have a := consume M p r O n m v bits src front.reverse []
  have b := restore M p r O n m v bits.reverse [] src front.reverse 0
  have c := prepend M p r O n m v front.reverse [] bits src bits.length
  have d := rebuild M p r O n m v front [] (front ++ bits) src bits.length
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil,Nat.zero_add,List.reverse_nil,
    List.nil_append] at a b c d
  exact widen M p r O (follow M p r O (one M p r O enter)
    (follow M p r O a (follow M p r O b (follow M p r O c d)))) (by omega)

end

end NPOracle.BitOracleRepeat
