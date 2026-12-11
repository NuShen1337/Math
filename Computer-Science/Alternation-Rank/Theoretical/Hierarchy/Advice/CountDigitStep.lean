import Theoretical.Hierarchy.Advice.CountDigitModel
import Theoretical.Machines.BitOracle.BitOracleReplaceBridge
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.CountDigit

open Turing StateTransition BitOracleTime BitOracleReplay
open BitOracleReplace (Segment)
open BitMachineCompose (init_at init_else)
open ThresholdEncoding

variable (M : BitOracleTime.Machine) (O : List Bool → Bool)

abbrev Runs := Segment ((machine M).step O)

theorem command (l : Control) (v : Reg M) (w : Tapes M) :
    (machine M).step O ⟨some (.inl l),v,w⟩ = some (TM2.stepAux (control M l) v w) := rfl

theorem work (w : Work M) (idx rev : List Bool) (k : M.base.K) (xs : List (M.base.Γ k)) :
    letI := M.base.kDecidableEq
    Function.update (bank M w idx rev) (.inl k) xs =
      bank M (Function.update w k xs) idx rev := by
  let _ := M.base.kDecidableEq
  funext j
  cases j with
  | inl j =>
    by_cases e : j = k
    · subst j; simp [bank]
    · simp [Function.update,e,bank]
  | inr j => cases j <;> rfl

theorem index (w : Work M) (idx rev xs : List Bool) :
    Function.update (bank M w idx rev) (.inr false) xs = bank M w xs rev := by
  funext j
  rcases j with (j|(_|_)) <;> rfl

theorem scratch (w : Work M) (idx rev xs : List Bool) :
    Function.update (bank M w idx rev) (.inr true) xs = bank M w idx xs := by
  funext j
  rcases j with (j|(_|_)) <;> rfl



private theorem place_other (w u : Work M) (i : Nat) :
    StackPhaseLink.place (phase M) (bank M w (List.replicate i true) []) u =
      bank M u (List.replicate i true) [] := by
  apply StackPhaseLink.place_agrees _ (fun _ _ => Sum.inl.inj)
  · exact fun _ => rfl
  · rintro (j|j) outside
    · exact False.elim (outside ⟨j,rfl⟩)
    · cases j <;> rfl

theorem core (i : Nat) (c d : M.base.Cfg) (step : M.step O c = some d) :
    (machine M).step O (image M i c) = some (image M i d) := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => cases step
  | some l =>
    let reply := O ((w M.queryStack).map M.queryAlphabet)
    have source : TM2.stepAux (instruction M l reply) v w = d := by
      cases e : M.calls l <;>
        simp [instruction,Machine.step,e,FinTM2.step,TM2.step,reply] at step ⊢ <;>
        exact Option.some.inj step
    let t := bank M w (List.replicate i true) []
    have sim := StackPhaseLink.code_aux (phase M) (fun _ _ => Sum.inl.inj) (fun _ => rfl)
      t (instruction M l reply) v w
    rw [source] at sim
    unfold StackPhaseLink.image t at sim
    rw [place_other,place_other] at sim
    change (if M.calls l then some (TM2.stepAux (StackPhaseLink.code (phase M) (M.resume l reply))
      (v,none) t) else some (TM2.stepAux (StackPhaseLink.code (phase M) (M.base.m l))
      (v,none) t)) = _
    cases e : M.calls l <;> simp only [instruction,e,Bool.false_eq_true,↓reduceIte] at sim ⊢ <;>
      exact congrArg some sim

private def loading (n : Nat) (s : List Bool) :=
  stage M .read M.base.initialState (initial M s).stk n []

private theorem start (s : List Bool) : initial (machine M) s = loading M 0 s := by
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k
  change Stack M at k
  cases k with
  | inl k =>
    by_cases e : k = M.base.k₀
    · subst k
      exact (init_at (machine M).base _).trans (init_at M.base _).symm
    · have ne : Sum.inl k ≠ (machine M).base.k₀ := fun eq => e (Sum.inl.inj eq)
      exact (init_else (machine M).base _ ne).trans (init_else M.base _ e).symm
  | inr k => cases k <;> rfl

private theorem pop (b : Bool) (s : List Bool) :
    letI := M.base.kDecidableEq
    Function.update (initial M (b::s)).stk M.base.k₀
      ((initial M (b::s)).stk M.base.k₀).tail = (initial M s).stk := by
  let _ := M.base.kDecidableEq
  funext j
  by_cases e : j = M.base.k₀
  · subst j; simp [initial,init_at]
  · simp [initial,Function.update,e,init_else _ _ e]

private theorem input_step (b : Bool) (s : List Bool) (n : Nat) :
    (machine M).step O (loading M n (b::s)) =
      some (if b then loading M (n+1) s else image M n (initial M s)) := by
  unfold loading stage
  erw [command M O]
  simp only [control,TM2.stepAux,go,digit]
  erw [work]
  simp only [bank, pop,index]
  cases b <;> simp [initial,List.replicate_succ,image,initList] <;> rfl

private theorem load (s : List Bool) (n i : Nat) :
    Runs M O (loading M n (unary i ++ s)) (image M (n+i) (initial M s)) (i+1) := by
  induction i generalizing n with
  | zero => exact Segment.single (input_step M O false s n)
  | succ i ih =>
    have step : (machine M).step O (loading M n (unary (i+1) ++ s)) =
        some (loading M (n+1) (unary i ++ s)) := input_step M O true _ n
    have seq := Segment.join (Segment.single step) (ih (n+1))
    rw [show n+1+i = n+(i+1) by omega,show 1+(i+1) = i+1+1 by omega] at seq
    exact seq

theorem enter (s : List Bool) (i : Nat) :
    Runs M O (initial (machine M) (unary i ++ s)) (image M i (initial M s)) (i+1) := by
  rw [start]
  simpa only [Nat.zero_add] using load M O s 0 i

end NPOracle.CountDigit
