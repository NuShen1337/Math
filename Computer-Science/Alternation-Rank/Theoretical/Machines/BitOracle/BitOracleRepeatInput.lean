import Theoretical.Machines.BitOracle.BitOracleRepeatStep
import Theoretical.Machines.Core.UnaryScheduleTM

namespace NPOracle.BitOracleRepeat

open Turing StateTransition BitOracleTime Polynomial

noncomputable section

variable (M : Machine) (p r : Polynomial Nat) (O : List Bool → Bool)

def bank (work : Work M) (src front rev : List Bool) (s : UnaryScheduleTM.Tapes 2)
    (votes : List Bool) : Tapes M
  | .inl k => work k
  | .inr (.inl .source) => src
  | .inr (.inl .front) => front
  | .inr (.inl .scratch) => rev
  | .inr (.inr (.inl k)) => s k
  | .inr (.inr (.inr .input)) => votes
  | .inr (.inr (.inr _)) => []

def config (l : Control) (t : Tapes M) : Cfg M p r := ⟨some (.inl l),.inr (false,none),t⟩

def seed (n : Nat) : UnaryScheduleTM.Tapes 2
  | .inl false => List.replicate n true
  | _ => []

def pool (n w m : Nat) : UnaryScheduleTM.Tapes 2 :=
  UnaryScheduleTM.bank (List.replicate n true) [] n false 0 (fun i => if i = 0 then w else m)

def staging (l : Control) (src front : List Bool) (j n : Nat) :=
  config M p r l (bank M (fun _ => []) src front (List.replicate j true) (seed n) [])

def ready (src front : List Bool) (n w m : Nat) (votes : List Bool) :=
  config M p r .next (bank M (fun _ => []) src front.reverse [] (pool n w m) votes)

private theorem initial (bits : List Bool) :
    initList (machine M p r).base bits = staging M p r .header bits [] 0 0 := by
  refine congrArg (TM2.Cfg.mk (some (.inl Control.header : Label M p r)) (.inr (false,none) : Register M)) ?_
  funext k
  rcases k with k|((a)|((b|b)|c))
  · rfl
  · cases a <;> rfl
  · cases b <;> rfl
  · rfl
  · cases c <;> rfl

local macro "parse" : tactic =>
  `(tactic| simp [staging, config, machine, Machine.step, FinTM2.step, TM2.step, calls, instructions,
      control, pop, moveTo, bit, localReg, bank, aux, sched, seed, TM2.stepAux, List.replicate_succ, Function.update] <;>
      congr 2 <;> funext k <;> rcases k with k|(a|((b|b)|c)) <;>
        first | rfl | cases a <;> rfl | cases c <;> rfl | cases b <;> first | rfl | simp [bank,seed,List.replicate_succ])

private theorem header (n j : Nat) (tail : List Bool) :
    RunsIn M p r O (staging M p r .header (List.replicate n true ++ tail) (List.replicate j true) j j)
      (staging M p r .header tail (List.replicate (j+n) true) (j+n) (j+n)) n := by
  induction n generalizing j with
  | zero => exact refl M p r O _
  | succ n ih =>
    have step : (machine M p r).step O
        (staging M p r .header (true :: (List.replicate n true ++ tail)) (List.replicate j true) j j) =
        some (staging M p r .header (List.replicate n true ++ tail) (List.replicate (j+1) true) (j+1) (j+1)) := by
      parse
    rw [List.replicate_succ,List.cons_append,show j+(n+1) = j+1+n by omega,Nat.add_comm n 1]
    exact follow M p r O (one M p r O step) (ih _)

private theorem body (n : Nat) (word rest front : List Bool) :
    RunsIn M p r O (staging M p r .body (word ++ rest) front word.length n)
      (staging M p r .body rest (word.reverse ++ front) 0 n) word.length := by
  induction word generalizing front with
  | nil => exact refl M p r O _
  | cons b w ih =>
    have step : (machine M p r).step O (staging M p r .body (b :: (w ++ rest)) front (w.length+1) n) =
        some (staging M p r .body (w ++ rest) (b::front) w.length n) := by parse
    rw [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact widen M p r O (follow M p r O (one M p r O step) (ih _)) (by omega)

def frontWord (word : List Bool) := ThresholdEncoding.unary word.length ++ word

theorem front_length (word : List Bool) : (frontWord word).length = 2 * word.length + 1 := by
  simp [frontWord,ThresholdEncoding.unary]; omega

private theorem schedule (n : Nat) (front src : List Bool) :
    RunsIn M p r O (staging M p r .body src front.reverse 0 n)
      (ready M p r src front n (p.eval n) (r.eval n) []) (1 + (UnaryScheduleTM.timeBound (plan p r)).eval n) := by
  let P := schedulePhase M p r
  let word := List.replicate n true
  let t := bank M (fun _ => []) src front.reverse [] (seed n) []
  have inj : Function.Injective P.slot := fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
  have run := local_run M p r O P inj (fun _ => rfl) (fun _ => rfl)
    (UnaryScheduleTM.instructions (plan p r)) (fun _ => rfl) t (UnaryScheduleTM.run_schedule (plan p r) word)
  have start : StackPhaseLink.image P t (initList (UnaryScheduleTM.machine (plan p r)) word) =
      (⟨some (P.label (.inl false)),.inr (false,none),t⟩ : Cfg M p r) := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false,none) : Register M)) ?_
    apply StackPhaseLink.place_agrees P inj
    · rintro (b|b)
      · cases b <;> rfl
      · rfl
    · exact fun _ _ => rfl
  have stop : StackPhaseLink.image P t (UnaryScheduleTM.final (plan p r) word) =
      ready M p r src front n (p.eval n) (r.eval n) [] := by
    have eq : (UnaryScheduleTM.final (plan p r) word).stk = pool n (p.eval n) (r.eval n) := by
      simp only [UnaryScheduleTM.final, word, List.length_replicate, pool]
      congr 1
      funext i
      by_cases h : i = 0 <;> simp [plan,h]
    refine congrArg (TM2.Cfg.mk _ (.inr (false,none) : Register M)) ?_
    apply StackPhaseLink.place_agrees P inj
    · rw [eq]; exact fun _ => rfl
    · rintro (k|(a|(s|v))) outside
      · rfl
      · cases a <;> rfl
      · exact False.elim (outside ⟨s,rfl⟩)
      · cases v <;> rfl
  rw [start,stop,show word.length = n from List.length_replicate] at run
  refine follow M p r O (one M p r O ?_) run
  unfold t P
  parse

theorem prepare (word rest : List Bool) :
    let n := word.length
    let f := frontWord word
    RunsIn M p r O (initList (machine M p r).base (f ++ rest))
      (ready M p r rest f n (p.eval n) (r.eval n) [])
      (f.length + 1 + (UnaryScheduleTM.timeBound (plan p r)).eval n) := by
  let n := word.length
  let f := frontWord word
  let pre := List.replicate n true
  have h := header M p r O n 0 (false :: (word ++ rest))
  rw [Nat.zero_add] at h
  have sep : (machine M p r).step O (staging M p r .header (false :: (word ++ rest)) pre n n) =
      some (staging M p r .body (word ++ rest) (false::pre) n n) := by unfold pre; parse
  have h1 := follow M p r O (follow M p r O h (one M p r O sep)) (body M p r O n word rest (false::pre))
  have reversed : f.reverse = word.reverse ++ (false::pre) := by
    simp [f,frontWord,ThresholdEncoding.unary,pre,n]
  have h2 := schedule M p r O n f rest
  have shape : f ++ rest = pre ++ false :: (word ++ rest) := by
    simp [f,frontWord,ThresholdEncoding.unary,pre,n]
  rw [← reversed] at h1
  dsimp only
  rw [initial,shape]
  refine widen M p r O (follow M p r O h1 h2) ?_
  rw [front_length]
  unfold n; omega

end

end NPOracle.BitOracleRepeat
