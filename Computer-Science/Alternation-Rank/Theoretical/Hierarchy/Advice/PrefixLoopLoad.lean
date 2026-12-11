import Theoretical.Hierarchy.Advice.PrefixLoopStep

namespace NPOracle.PrefixSearch.Loop

open Turing StateTransition BitOracleTime BitOracleReplay ThresholdEncoding
open BitOracleReplace (Segment)

noncomputable section

variable (M : Machine) (O : List Bool → Bool)

local macro "spin" : tactic =>
  `(tactic| simp [state,machine,Machine.step,FinTM2.step,TM2.step,calls,instructions,control,
      pop,go,move,write,bit,localReg,TM2.stepAux,bank,List.replicate_succ] <;>
    congr 2 <;> funext j <;> rcases j with k|a <;> first | rfl | cases a <;> rfl |
      by_cases h : k = M.base.k₀ <;> simp [Function.update,h,bank,initial,initList] <;> subst k <;> rfl)

private theorem copyCoins (src f k s : List Bool) :
    Runs M O (state M .coins src f k s [] [])
      (state M .suffix src f k s [] src) (2*src.length + 2) := by
  have a := scan M O (fun x y => state M .coins x f k s y []) (by intros; spin) src []
  have b := scan M O (fun x y => state M .restoreCoins y f k s x y)
    (by intros; spin) src.reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  have step1 : Runs M O (state M .coins [] f k s src.reverse [])
      (state M .restoreCoins [] f k s src.reverse []) 1 := single M O (by spin)
  have step2 : Runs M O (state M .restoreCoins src f k s [] src)
      (state M .suffix src f k s [] src) 1 := single M O (by spin)
  exact Segment.extend (Segment.join (Segment.join a step1) (Segment.join b step2)) (by omega)

private theorem copySuffix (src f k s : List Bool) :
    Runs M O (state M .suffix src f k s [] src)
      (state M .pad src f k s [] (false :: (s ++ src))) (2*s.length + 2) := by
  have a := scan M O (fun x y => state M .suffix src f k x y src) (by intros; spin) s []
  have b := scan M O (fun x y => state M .restoreSuffix src f k y x (y ++ src))
    (by intros; spin) s.reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.nil_append] at a b
  have step1 : Runs M O (state M .suffix src f k [] s.reverse src)
      (state M .restoreSuffix src f k [] s.reverse src) 1 := single M O (by spin)
  have step2 : Runs M O (state M .restoreSuffix src f k s [] (s ++ src))
      (state M .pad src f k s [] (false :: (s ++ src))) 1 := single M O (by spin)
  exact Segment.extend (Segment.join (Segment.join a step1) (Segment.join b step2)) (by omega)

private theorem pad (src f s inp : List Bool) (k : Nat) :
    Runs M O (state M .pad src f (List.replicate k true) s [] (false :: inp))
      (state M .prepend src f (List.replicate k true) s [] (unary k ++ inp)) (2*k+2) := by
  let t := List.replicate k true
  have a := scan M O (fun x y => state M .pad src f x s y (y ++ false :: inp))
    (by intros; spin) t []
  have b := scan M O (fun x y => state M .restorePad src f y s x (unary k ++ inp))
    (by intros; spin) t []
  simp only [t,List.append_nil,List.reverse_replicate,List.length_replicate,List.nil_append] at a b
  have step1 : Runs M O (state M .pad src f [] s t (t ++ false :: inp))
      (state M .restorePad src f [] s t (unary k ++ inp)) 1 := single M O (by
        simp only [unary,List.append_assoc,List.singleton_append,t]
        spin)
  have step2 : Runs M O (state M .restorePad src f t s [] (unary k ++ inp))
      (state M .prepend src f t s [] (unary k ++ inp)) 1 := single M O (by spin)
  exact Segment.extend (Segment.join (Segment.join a step1) (Segment.join b step2)) (by omega)

private theorem prepend (src front s inp : List Bool) (k : Nat) :
    Runs M O (state M .prepend src front.reverse (List.replicate k true) s [] inp)
      (working M src front k s (initial M (front ++ inp))) (2*front.length+2) := by
  let t := List.replicate k true
  have a := scan M O (fun x y => state M .prepend src x t s y (y ++ inp))
    (by intros; spin) front.reverse []
  have b := scan M O (fun x y => state M .rebuild src y t s x (front ++ inp))
    (by intros; spin) front []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.nil_append] at a b
  have step1 : Runs M O (state M .prepend src [] t s front (front ++ inp))
      (state M .rebuild src [] t s front (front ++ inp)) 1 := single M O (by spin)
  have step2 := single M O (loaded M O src front k s (front ++ inp))
  exact Segment.extend (Segment.join (Segment.join a step1) (Segment.join b step2)) (by omega)

theorem load (src front s : List Bool) (k : Nat) :
    Runs M O (ready M src front (k+1) s)
      (working M src front k s (initial M (front ++ (unary k ++ (s ++ src)))))
      (2*(front.length+(k+1+s.length)+src.length)+7) := by
  let t := List.replicate k true
  have start : Runs M O (ready M src front (k+1) s)
      (state M .coins src front.reverse t s [] []) 1 := single M O (by unfold ready t; spin)
  have run := Segment.join (Segment.join (Segment.join (Segment.join start
    (copyCoins M O src front.reverse t s)) (copySuffix M O src front.reverse t s))
    (pad M O src front.reverse s (s ++ src) k)) (prepend M O src front s _ k)
  exact Segment.extend run (by omega)

end

end NPOracle.PrefixSearch.Loop
