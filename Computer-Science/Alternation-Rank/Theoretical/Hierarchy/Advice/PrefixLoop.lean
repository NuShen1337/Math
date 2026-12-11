import Theoretical.Hierarchy.Advice.PrefixLoopIO
import Theoretical.Hierarchy.Advice.PrefixLoopRound
import Theoretical.Hierarchy.Advice.PrefixTester
import Theoretical.Machines.BitOracle.BitOracleSequenceModel

namespace NPOracle.PrefixSearch.Loop

open Turing StateTransition BitOracleTime BitOracleReplay ThresholdEncoding RawSATBatch
open BitOracleRepeat (DecidesOn)
open BitOracleReplace (Segment)
open BitOracleSequence (Clean)

noncomputable section

variable (P : Tester) (R : Task) (w : List Bool) (t : Transcript (P.coins.eval (R.size w)))

def candidate := (R.tree w).eval (P.oracle (n := R.size w) t)

def input := packet (R.width w) (header R w) (List.ofFn t)

def output := header R w ++ candidate P R w t

def time := totalTime P.machine (header R w).length (R.width w) (P.coins.eval (R.size w))
  (P.time.eval (R.size w))

theorem call (hP : P.Runs) (k : Nat) (s : List Bool) (e : k+1+s.length = R.width w) :
    DecidesOn P.machine answerBit (header R w ++ (unary k ++ (s ++ List.ofFn t)))
      (P.time.eval (R.size w)) (P.oracle (n := R.size w) t (Task.request w k s)) := by
  have len : (Task.request w k s).length = R.size w := by
    simp only [Task.request,SATQueryCertificate.frame,List.length_append,unary_length,Task.size,e]
  have raw : beforeInput (Task.request w k s) t =
      header R w ++ (unary k ++ (s ++ List.ofFn t)) := by
    unfold beforeInput SATQueryCertificate.frame
    rw [len]
    simp only [Task.request,SATQueryCertificate.frame,header,List.append_assoc]
  rw [← raw]
  exact P.call hP _ len t

theorem grow_run (hP : P.Runs) (k : Nat) (s : List Bool) (e : k+s.length = R.width w) :
    let O := P.oracle (n := R.size w) t
    let c := (Task.grow w k s).eval O
    let src := List.ofFn t
    let f := header R w
    let cost := passTime P.machine f.length (R.width w) src.length (P.time.eval (R.size w))
    Runs P.machine answerBit (ready P.machine src f k s)
      (ready P.machine src f 0 c) (k * cost) := by
  induction k generalizing s with
  | zero =>
    simp only [zero_mul]
    exact refl P.machine answerBit _
  | succ k ih =>
    let b := P.oracle (n := R.size w) t (Task.request w k s)
    have first := pass P.machine answerBit (List.ofFn t) (header R w) k s _ b (call P R w t hP k s e)
    rw [e] at first
    have rest := ih ((!b)::s) (by simp only [List.length_cons]; omega)
    simp only [Nat.succ_mul,Nat.add_comm (k * _)]
    exact Segment.join first rest

theorem run (hP : P.Runs) :
    Clean (machine P.machine) answerBit (input P R w t) (output P R w t) (time P R w) := by
  let src := List.ofFn t
  let f := header R w
  let c := candidate P R w t
  have a := prepare P.machine answerBit f src (R.width w)
  have b := grow_run P R w t hP (R.width w) [] rfl
  have d := finish P.machine answerBit f src c
  have len : c.length = R.width w := (R.tree_size w _).1
  have tape : src.length = P.coins.eval (R.size w) := List.length_ofFn
  have seq := Segment.join (Segment.join a b) d
  have eq : done P.machine [] (f ++ c) =
      haltList (machine P.machine).base
        ((output P R w t).map (machine P.machine).outputAlphabet.symm) := by
    change _ = haltList (machine P.machine).base ((f ++ c).map id)
    rw [List.map_id_fun]
    refine congrArg (TM2.Cfg.mk _ _) ?_
    funext j
    rcases j with j|a
    · have z : (initial P.machine []).stk j = [] := by
        by_cases e : j = P.machine.base.k₀
        · subst j
          simp [initial]
        · exact BitMachineCompose.init_else _ _ e
      exact z.trans (BitMachineCompose.halt_else (machine P.machine).base (f ++ c)
        (k := .inl j) (fun h => by cases h)).symm
    · cases a <;> rfl
  rw [eq] at seq
  refine Segment.extend seq ?_
  change _ + _ * passTime P.machine f.length (R.width w) src.length _ +
    (src.length + 1 + (2*c.length + f.length + 4)) ≤ _
  rw [len,tape]
  exact le_rfl

end

end NPOracle.PrefixSearch.Loop
