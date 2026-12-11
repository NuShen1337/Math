import Theoretical.Hierarchy.Advice.PrefixLoopStep

namespace NPOracle.PrefixSearch.Loop

open Turing StateTransition BitOracleTime BitOracleReplay ThresholdEncoding
open BitOracleReplace (Segment)

noncomputable section

variable (M : Machine) (O : List Bool → Bool)

local macro "spin" : tactic =>
  `(tactic| simp [state,machine,Machine.step,FinTM2.step,TM2.step,calls,instructions,control,
      pop,go,move,write,bit,localReg,TM2.stepAux,bank,List.replicate_succ] <;>
    congr 2 <;> funext j <;> rcases j with k|a <;> first | rfl | cases a <;> rfl)

private theorem start (data : List Bool) :
    initial (machine M) data = state M .count data [] [] [] [] [] := by
  change initList (machine M).base (data.map id) = _
  rw [List.map_id_fun]
  simp only [initial,machine,state,initList,List.map_nil]
  congr 1
  funext i
  rcases i with i|a
  · simp [bank]
    rintro rfl
    rfl
  · cases a <;> rfl

private theorem count (n j : Nat) (tail : List Bool) :
    Runs M O (state M .count (List.replicate n true ++ tail) [] (List.replicate j true) [] [] [])
      (state M .count tail [] (List.replicate (j+n) true) [] [] []) n := by
  induction n generalizing j with
  | zero => exact refl M O _
  | succ n ih =>
    have a := ih (j+1)
    rw [show j+1+n = j+n.succ by omega] at a
    exact Segment.extend (Segment.join (single M O (by spin)) a) (by omega)

private theorem countFront (n j : Nat) (todo tail : List Bool) :
    Runs M O (state M .size (List.replicate n true ++ tail) [] todo [] (List.replicate j true) [])
      (state M .size tail [] todo [] (List.replicate (j+n) true) []) n := by
  induction n generalizing j with
  | zero => exact refl M O _
  | succ n ih =>
    have a := ih (j+1)
    rw [show j+1+n = j+n.succ by omega] at a
    exact Segment.extend (Segment.join (single M O (by spin)) a) (by omega)

private theorem hold (front seen todo src : List Bool) :
    Runs M O (state M .hold (front ++ src) seen todo [] (List.replicate front.length true) [])
      (state M .hold src (front.reverse ++ seen) todo [] [] []) front.length := by
  induction front generalizing seen with
  | nil => exact refl M O _
  | cons b xs ih =>
    have a := ih (b::seen)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact Segment.extend (Segment.join (single M O (by
      simp [state,machine,Machine.step,FinTM2.step,TM2.step,calls,instructions,control,
        pop,go,move,bit,localReg,TM2.stepAux,bank,List.replicate_succ,Function.update]
      congr 2
      funext k
      rcases k with k|a
      · rfl
      · cases a <;> rfl)) a) (by simp [Nat.add_comm])

theorem prepare (front src : List Bool) (n : Nat) :
    Runs M O (initial (machine M) (packet n front src))
      (ready M src front n []) (n + 2*front.length + 3) := by
  let t := List.replicate n true
  let p := List.replicate front.length true
  have a := count M O n 0 (false :: (p ++ false :: (front ++ src)))
  have b := countFront M O front.length 0 t (false :: (front ++ src))
  have c := hold M O front [] t src
  simp only [List.append_nil, Nat.zero_add] at a b c
  have ab : Runs M O (state M .count (false :: (p ++ false :: (front ++ src))) [] t [] [] [])
      (state M .size (p ++ false :: (front ++ src)) [] t [] [] []) 1 := single M O (by spin)
  have bc : Runs M O (state M .size (false :: (front ++ src)) [] t [] p [])
      (state M .hold (front ++ src) [] t [] p []) 1 := single M O (by spin)
  have cd : Runs M O (state M .hold src front.reverse t [] [] []) (ready M src front n []) 1 :=
    single M O (by unfold ready t; spin)
  rw [start]
  simp only [packet,unary,List.append_assoc,List.cons_append,List.nil_append]
  exact Segment.extend (Segment.join (Segment.join a ab)
    (Segment.join (Segment.join b bc) (Segment.join c cd))) (by omega)

def done (src out : List Bool) : Cfg M :=
  ⟨none,.inr (false,none),bank M (initial M []).stk src [] [] [] [] out⟩

private theorem discard (front src s : List Bool) :
    Runs M O (state M .discard src front.reverse [] s [] [])
      (state M .discard [] front.reverse [] s [] []) src.length := by
  induction src with
  | nil => exact refl M O _
  | cons b xs ih =>
    exact Segment.extend (Segment.join (single M O (by spin)) ih) (by simp [Nat.add_comm])

private theorem emit (front s : List Bool) :
    Runs M O (state M .discard [] front.reverse [] s [] []) (done M [] (front ++ s)) (2*s.length + front.length + 4) := by
  have a := scan M O (fun x y => state M .collect [] front.reverse [] x y []) (by intros; spin) s []
  have b := scan M O (fun x y => state M .emit [] front.reverse [] [] x [] y)
    (by intros; spin) s.reverse []
  have c := scan M O (fun x y => state M .finish [] x [] [] [] [] y)
    (by intros; spin) front.reverse s
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b c
  have first : Runs M O (state M .discard [] front.reverse [] s [] [])
      (state M .collect [] front.reverse [] s [] []) 1 := single M O (by spin)
  have ab : Runs M O (state M .collect [] front.reverse [] [] s.reverse [])
      (state M .emit [] front.reverse [] [] s.reverse []) 1 := single M O (by spin)
  have bc : Runs M O (state M .emit [] front.reverse [] [] [] [] s)
      (state M .finish [] front.reverse [] [] [] [] s) 1 := single M O (by spin)
  have cd : Runs M O (state M .finish [] [] [] [] [] [] (front ++ s))
      (done M [] (front ++ s)) 1 := single M O (by unfold done; spin)
  exact Segment.extend (Segment.join first (Segment.join (Segment.join a ab)
    (Segment.join (Segment.join b bc) (Segment.join c cd)))) (by omega)

theorem finish (front src s : List Bool) :
    Runs M O (ready M src front 0 s) (done M [] (front ++ s))
      (src.length + 1 + (2*s.length + front.length + 4)) := by
  have start : Runs M O (ready M src front 0 s)
      (state M .discard src front.reverse [] s [] []) 1 := single M O (by unfold ready; spin)
  exact Segment.extend (Segment.join (Segment.join start (discard M O front src s))
    (emit M O front s)) (by omega)

end

end NPOracle.PrefixSearch.Loop
