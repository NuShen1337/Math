import Theoretical.Hierarchy.Advice.PrefixLoopLoad
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.PrefixSearch.Loop

open Turing StateTransition BitOracleTime BitOracleReplay ThresholdEncoding
open BitOracleRepeat (DecidesOn slots growth work_size)
open BitOracleReplace (Segment)

noncomputable section

variable (M : Machine) (O : List Bool → Bool) (src front : List Bool) (k : Nat) (s : List Bool)

private theorem work_step (t : Tapes M) (a b : M.base.Cfg) (h : M.step O a = some b) :
    (machine M).step O (StackPhaseLink.image (workPhase M) t a) =
      some (StackPhaseLink.image (workPhase M) t b) := by
  let P := workPhase M
  have inj : Function.Injective P.slot := fun _ _ => Sum.inl.inj
  obtain ⟨tag,v,w⟩ := a
  cases tag with
  | none => cases h
  | some l =>
    let c : M.base.Cfg := ⟨some l,v,w⟩
    let reply := O ((w M.queryStack).map M.queryAlphabet)
    have read : (StackPhaseLink.image P t c).stk (.inl M.queryStack) = w M.queryStack :=
      StackPhaseLink.place_here P inj t w M.queryStack
    have step : TM2.stepAux (instruction M l reply) v w = b := by
      cases e : M.calls l <;>
        simp [instruction, Machine.step, e, FinTM2.step, TM2.step, reply] at h ⊢ <;> exact Option.some.inj h
    have sim := StackPhaseLink.code_aux P inj (fun _ => rfl) t (instruction M l reply) v w
    rw [step] at sim
    change (if M.calls l then some (TM2.stepAux (StackPhaseLink.code P
      (M.resume l (O (((StackPhaseLink.image P t c).stk (.inl M.queryStack)).map M.queryAlphabet))))
      (StackPhaseLink.image P t c).var (StackPhaseLink.image P t c).stk)
      else some (TM2.stepAux (StackPhaseLink.code P (M.base.m l))
      (StackPhaseLink.image P t c).var (StackPhaseLink.image P t c).stk)) = _
    rw [read]
    cases e : M.calls l <;> simp only [instruction,e,Bool.false_eq_true,↓reduceIte] at sim ⊢ <;>
      exact congrArg some sim

theorem run_inner {a b : M.base.Cfg} {time : Nat}
    (ran : Nonempty (EvalsToInTime (M.step O) a (some b) time)) :
    Runs M O (working M src front k s a) (working M src front k s b) time := by
  let t := bank M (fun _ => []) src front.reverse (List.replicate k true) s [] []
  have eq (c : M.base.Cfg) :
      StackPhaseLink.image (workPhase M) t c = working M src front k s c := by
    refine congrArg (TM2.Cfg.mk _ (.inl c.var : Register M)) ?_
    apply StackPhaseLink.place_agrees _ (fun _ _ => Sum.inl.inj)
    · exact fun _ => rfl
    · rintro (j|a) outside
      · exact False.elim (outside ⟨j,rfl⟩)
      · cases a <;> rfl
  rw [← eq,← eq]
  exact map_timed_run _ (work_step M O t) ran

def clearing (t : Work M) : Cfg M :=
  ⟨some ((clearPhase M).label 0),.inr (false,none),
    bank M t src front.reverse (List.replicate k true) s [] []⟩

private theorem vote (c : M.base.Cfg) (b : Bool) (halt : c.l = none)
    (out : (c.stk M.base.k₁).map M.outputAlphabet = [b]) :
    (machine M).step O (working M src front k s c) =
      some (clearing M src front k ((!b)::s) c.stk) := by
  have head : (c.stk M.base.k₁).head?.map M.outputAlphabet = some b := by
    rw [← List.head?_map,out]; rfl
  simp [working,halt,machine,Machine.step,FinTM2.step,TM2.step,calls,instructions,control,
    bit,localReg,TM2.stepAux,bank,head,clearing]
  congr 2
  funext j
  rcases j with j|a
  · rfl
  · cases a <;> rfl

theorem erase (t : Work M) (size : Nat) (h : ∀ j, (t j).length ≤ size) :
    Runs M O (clearing M src front k s t) (ready M src front k s)
      ((slots M).length * (size+1) + 1) := by
  let _ := M.base.kFin
  let _ := M.base.Γk₀Fin
  let P := clearPhase M
  let frame := bank M t src front.reverse (List.replicate k true) s [] []
  have inj : Function.Injective P.slot := fun _ _ => Sum.inl.inj
  have start : StackPhaseLink.image P frame (StackClearTM.ready (slots M) 0 t) =
      clearing M src front k s t := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false,none) : Register M)) ?_
    exact StackPhaseLink.place_agrees P inj _ _ _ (fun _ => rfl) (fun _ _ => rfl)
  have stop : StackPhaseLink.image P frame (StackClearTM.final (slots M) t) =
      ready M src front k s := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false,none) : Register M)) ?_
    apply StackPhaseLink.place_agrees P inj
    · intro j
      change (initial M []).stk j = StackClearTM.erased (slots M) t j
      by_cases e : j = M.base.k₀
      · subst j
        simp [initial,StackClearTM.erased,slots]
      · simp [initial,BitMachineCompose.init_else _ _ e,StackClearTM.erased,slots]
    · rintro (j|a) outside
      · exact False.elim (outside ⟨j,rfl⟩)
      · cases a <;> rfl
  rw [← start,← stop]
  refine map_timed_run (StackPhaseLink.image P frame) ?_
    (StackClearTM.run_clear (slots M) M.base.k₀ M.base.k₁ t size h)
  rintro ⟨tag,v,u⟩ d hd
  cases tag with
  | none => cases hd
  | some l =>
    exact StackPhaseLink.embed_step P inj (fun _ => rfl) frame
      (StackClearTM.instructions (slots M)) (instructions M) (fun _ => rfl) hd

theorem pass (time : Nat) (b : Bool)
    (h : DecidesOn M O (front ++ (unary k ++ (s ++ src))) time b) :
    Runs M O (ready M src front (k+1) s) (ready M src front k ((!b)::s))
      (passTime M front.length (k+1+s.length) src.length time) := by
  obtain ⟨c,ran,halt,out⟩ := h
  have size (j : M.base.K) :
      (c.stk j).length ≤ front.length + (k+1+s.length) + src.length + time * growth M := by
    refine (work_size M O ran j).trans (Nat.add_le_add_right ?_ _)
    by_cases e : j = M.base.k₀
    · subst j
      simp only [initial,BitMachineCompose.init_at,List.length_map,List.length_append,unary_length]
      omega
    · simp [initial,BitMachineCompose.init_else _ _ e]
  have a := load M O src front s k
  have b1 := run_inner M O src front k s ran
  have d := single M O (vote M O src front k s c b halt out)
  have e := erase M O src front k ((!b)::s) c.stk _ size
  exact Segment.extend (Segment.join (Segment.join a b1) (Segment.join d e)) (by unfold passTime; omega)

end

end NPOracle.PrefixSearch.Loop
