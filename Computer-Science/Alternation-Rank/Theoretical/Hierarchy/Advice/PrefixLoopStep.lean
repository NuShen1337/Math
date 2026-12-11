import Theoretical.Hierarchy.Advice.PrefixLoopModel
import Theoretical.Machines.BitOracle.BitOracleReplaceBridge
import Theoretical.Machines.BitOracle.BitOracleRepeatStep
import Theoretical.Machines.Core.StackClearTM

namespace NPOracle.PrefixSearch.Loop

open Turing StateTransition BitOracleTime BitOracleReplay
open BitOracleReplace (Segment)

noncomputable section

variable (M : Machine) (O : List Bool → Bool)

abbrev Runs (a b : Cfg M) (n : Nat) := Segment ((machine M).step O) a b n

def bank (work : Work M) (src front todo chosen tmp out : List Bool) : Tapes M
  | .inl k => work k
  | .inr .source => src
  | .inr .front => front
  | .inr .todo => todo
  | .inr .chosen => chosen
  | .inr .scratch => tmp
  | .inr .output => out

def state (l : Control) (src front todo chosen tmp inp : List Bool) (out : List Bool := []) :
    Cfg M :=
  ⟨some (.inl l),.inr (false,none),bank M (initial M inp).stk src front todo chosen tmp out⟩

def ready (src front : List Bool) (k : Nat) (s : List Bool) :=
  state M .next src front.reverse (List.replicate k true) s [] []

def working (src front : List Bool) (k : Nat) (s : List Bool) (c : M.base.Cfg) : Cfg M :=
  ⟨some (c.l.elim (.inl .vote) (fun l => .inr (.inl l))),.inl c.var,
    bank M c.stk src front.reverse (List.replicate k true) s [] []⟩

theorem single {a b : Cfg M} (h : (machine M).step O a = some b) : Runs M O a b 1 :=
  Segment.single h

theorem refl (a : Cfg M) : Runs M O a a 0 := ⟨⟨⟨0,rfl⟩,le_rfl⟩⟩

theorem scan (f : List Bool → List Bool → Cfg M)
    (step : ∀ (b : Bool) xs ys, (machine M).step O (f (b::xs) ys) = some (f xs (b::ys)))
    (xs ys : List Bool) : Runs M O (f xs ys) (f [] (xs.reverse ++ ys)) xs.length := by
  induction xs generalizing ys with
  | nil => exact refl M O _
  | cons b xs ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1]
      using Segment.join (single M O (step b xs ys)) (ih (b::ys))

theorem push_input (src front todo chosen tmp inp out : List Bool) (b : Bool) :
    Function.update (bank M (initial M inp).stk src front todo chosen tmp out) (.inl M.base.k₀)
      (M.inputAlphabet.symm b :: (initial M inp).stk M.base.k₀) =
    bank M (initial M (b::inp)).stk src front todo chosen tmp out := by
  funext k
  cases k with
  | inr a => rw [Function.update_of_ne (by simp)]; cases a <;> rfl
  | inl k =>
    by_cases e : k = M.base.k₀
    · subst k
      rw [Function.update_self]
      simp only [bank,initial,BitMachineCompose.init_at,List.map_cons]
    · rw [Function.update_of_ne (by simp [e])]
      simp only [bank,initial,BitMachineCompose.init_else _ _ e]

theorem loaded (src front : List Bool) (k : Nat) (s inp : List Bool) :
    (machine M).step O (state M .rebuild src front.reverse (List.replicate k true) s [] inp) =
    some (working M src front k s (initial M inp)) := by
  simp [state,working,initial,initList,machine,Machine.step,FinTM2.step,TM2.step,calls,instructions,
    control,pop,go,move,bit,localReg,TM2.stepAux,bank]
  congr 2
  funext k
  rcases k with k|a
  · rfl
  · cases a <;> rfl

end

end NPOracle.PrefixSearch.Loop
