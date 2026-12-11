import Theoretical.Hierarchy.Advice.RandomQuerySchedule

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

open ThresholdEncoding

variable (n m : Nat) (rest : List Bool)

def writing (l : Ctrl) (rev coins out : List Bool) (j : Nat) :=
  config G p q (.inl l) (banks G (fun _ => []) rest rev coins out (pool n n 0) (pool j m 0))

local macro "write_step" : tactic =>
  `(tactic| simp [machine,FinTM2.step,TM2.step,instructions,taking,writing,config,banks,
      jump,pop,takeBit,readReg,bit,port,wordTape,countTape,sched,TM2.stepAux,Function.update,
      pool,UnaryScheduleTM.bank,List.replicate_succ] <;>
    congr 2 <;> funext k <;> rcases k with k|(a|⟨b,(u|((s|s)|i))⟩) <;>
      first
      | rfl
      | cases a <;> rfl
      | cases b <;> cases s <;> rfl
      | cases b <;> cases u <;> first | rfl | simp [Function.update,banks,pool,UnaryScheduleTM.bank,List.replicate_succ]
      | (have hi : i = 0 := by omega
         subst i; cases b <;> first | rfl | simp [Function.update,banks,pool,UnaryScheduleTM.bank,List.replicate_succ]))

private theorem take_block (bits rev coins : List Bool) :
    RunsIn G p q (taking G p q (bits ++ rest) rev coins n m bits.length)
      (writing G p q n m rest .coins rev (bits.reverse ++ coins) [] m) (bits.length+1) := by
  induction bits generalizing coins with
  | nil => apply one; write_step
  | cons b bits ih =>
    have step : (machine G p q).step (taking G p q (b :: (bits ++ rest)) rev coins n m (bits.length+1)) =
        some (taking G p q (bits ++ rest) rev (b::coins) n m bits.length) := by write_step
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.length_cons]
    exact widen G p q (follow G p q (one G p q step) (ih _)) (by omega)

private theorem put_coins (bits rev out : List Bool) :
    RunsIn G p q (writing G p q n m rest .coins rev bits out m)
      (writing G p q n m rest .emit rev [] (bits.reverse ++ out) m) (bits.length+1) := by
  induction bits generalizing out with
  | nil => apply one; write_step
  | cons b bits ih =>
    have step : (machine G p q).step (writing G p q n m rest .coins rev (b::bits) out m) =
        some (writing G p q n m rest .coins rev bits (b::out) m) := by write_step
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact widen G p q (follow G p q (one G p q step) (ih _)) (by omega)

private theorem put_word (rev out : List Bool) :
    RunsIn G p q (writing G p q n m rest .emit rev [] out m)
      (writing G p q n m rest .mark [] [] (false::(rev.reverse ++ out)) m) (rev.length+1) := by
  induction rev generalizing out with
  | nil => apply one; write_step
  | cons b rev ih =>
    have step : (machine G p q).step (writing G p q n m rest .emit (b::rev) [] out m) =
        some (writing G p q n m rest .emit rev [] (b::out) m) := by write_step
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact widen G p q (follow G p q (one G p q step) (ih _)) (by omega)

def done (out : List Bool) : Cfg G p q :=
  ⟨none,.inr none,banks G (fun _ => []) rest [] [] out (pool n n 0) (pool 0 m 0)⟩

private theorem put_marks (j : Nat) (out : List Bool) :
    RunsIn G p q (writing G p q n m rest .mark [] [] out j)
      (done G p q n m rest (List.replicate j true ++ out)) (j+1) := by
  induction j generalizing out with
  | zero => apply one; unfold done; write_step
  | succ j ih =>
    have step : (machine G p q).step (writing G p q n m rest .mark [] [] out (j+1)) =
        some (writing G p q n m rest .mark [] [] (true::out) j) := by write_step
    have join : List.replicate (j+1) true ++ out = List.replicate j true ++ true :: out := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [join]
    exact widen G p q (follow G p q (one G p q step) (ih _)) (by omega)

theorem output_frame (query coins : List Bool) :
    RunsIn G p q (taking G p q (coins ++ rest) query.reverse [] n query.length coins.length)
      (done G p q n query.length rest (frame query coins)) (2*coins.length + 2*query.length + 4) := by
  have a := take_block G p q n query.length rest coins query.reverse []
  have b := put_coins G p q n query.length rest coins.reverse query.reverse []
  have c := put_word G p q n query.length rest query.reverse coins
  have d := put_marks G p q n query.length rest query.length (false::(query ++ coins))
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c
  simp only [frame,unary,List.append_assoc,List.singleton_append]
  exact widen G p q (follow G p q (follow G p q (follow G p q a b) c) d) (by omega)

end

end NPOracle.RandomQuery
