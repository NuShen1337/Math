import Theoretical.Machines.BitOracle.BitOracleRepeatLoad
import Theoretical.Machines.Core.StackClearTM

namespace NPOracle.BitOracleRepeat

open Turing StateTransition BitOracleTime Polynomial

noncomputable section

variable (M : Machine) (p r : Polynomial Nat) (O : List Bool → Bool)

open BitOracleReplay

variable (n m : Nat) (v front src : List Bool) (w : Nat)

private theorem run_inner {a b : M.base.Cfg} {time : Nat} {qs : List (List Bool)}
    (ran : TraceWithin (M.step O) M.queryAt a b time qs) :
    RunsIn M p r O (working M p r n m v src front w a) (working M p r n m v src front w b) time qs := by
  let t := bank M (fun _ => []) src front.reverse [] (pool n w m) v
  have eq (c : M.base.Cfg) : StackPhaseLink.image (workPhase M p r) t c = working M p r n m v src front w c := by
    refine congrArg (TM2.Cfg.mk _ (.inl c.var : Register M)) ?_
    apply StackPhaseLink.place_agrees _ (fun _ _ => Sum.inl.inj)
    · exact fun _ => rfl
    · rintro (k|(a|(u|b))) outside
      · exact False.elim (outside ⟨k,rfl⟩)
      · cases a <;> rfl
      · rfl
      · cases b <;> rfl
  rw [← eq,← eq]
  exact work_run M p r O t ran

def clearing (t : Work M) : Cfg M p r :=
  ⟨some ((clearPhase M p r).label 0),.inr (false,none),bank M t src front.reverse [] (pool n w m) v⟩

private theorem vote (c : M.base.Cfg) (b : Bool) (halt : c.l = none)
    (out : (c.stk M.base.k₁).map M.outputAlphabet = [b]) :
    (machine M p r).step O (working M p r n m v src front w c) =
      some (clearing M p r n m (b::v) front src w c.stk) := by
  have head : (c.stk M.base.k₁).head?.map M.outputAlphabet = some b := by
    rw [← List.head?_map,out]; rfl
  simp [working,halt,machine,Machine.step,FinTM2.step,TM2.step,calls,instructions,control,
    moveTo,bit,localReg,TM2.stepAux,tally,bank,head,clearing]
  congr 2
  funext k
  rcases k with k|(a|(u|d))
  · rfl
  · cases a <;> rfl
  · rfl
  · cases d <;> rfl

private theorem erase (t : Work M) (size : Nat) (h : ∀ k, (t k).length ≤ size) :
    RunsIn M p r O (clearing M p r n m v front src w t) (ready M p r src front n w m v)
      ((slots M).length * (size+1) + 1) := by
  let _ := M.base.kFin
  let _ := M.base.Γk₀Fin
  let P := clearPhase M p r
  let frame := bank M t src front.reverse [] (pool n w m) v
  have inj : Function.Injective P.slot := fun _ _ => Sum.inl.inj
  have run := local_run M p r O P inj (fun _ => rfl) (fun _ => rfl)
    (StackClearTM.instructions (slots M)) (fun _ => rfl) frame
    (StackClearTM.run_clear (slots M) M.base.k₀ M.base.k₁ t size h)
  have start : StackPhaseLink.image P frame (StackClearTM.ready (slots M) 0 t) =
      clearing M p r n m v front src w t := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false,none) : Register M)) ?_
    exact StackPhaseLink.place_agrees P inj _ _ _ (fun _ => rfl) (fun _ _ => rfl)
  have stop : StackPhaseLink.image P frame (StackClearTM.final (slots M) t) =
      ready M p r src front n w m v := by
    refine congrArg (TM2.Cfg.mk _ (.inr (false,none) : Register M)) ?_
    apply StackPhaseLink.place_agrees P inj
    · intro k
      change [] = StackClearTM.erased (slots M) t k
      simp [StackClearTM.erased,slots]
    · rintro (k|(a|(u|d))) outside
      · exact False.elim (outside ⟨k,rfl⟩)
      · cases a <;> rfl
      · rfl
      · cases d <;> rfl
  rw [← start,← stop]
  exact run

def roundTime (f w time : Nat) :=
  2*w + 2*f + 6 + time + ((slots M).length * (f+w + time * growth M + 1) + 1)

theorem run_copy (bits : List Bool) (time : Nat) (b : Bool) {qs : List (List Bool)}
    (h : Reports M O (front ++ bits) time qs b) :
    RunsIn M p r O (ready M p r (bits ++ src) front n bits.length (m+1) v)
      (ready M p r src front n bits.length m (b::v)) (roundTime M front.length bits.length time) qs := by
  obtain ⟨c,ran,halt,out⟩ := h
  have size (k : M.base.K) : (c.stk k).length ≤ front.length + bits.length + time * growth M := by
    refine (work_size M O ran.to_run k).trans (Nat.add_le_add_right ?_ _)
    by_cases e : k = M.base.k₀
    · subst k
      simp [initial,BitMachineCompose.init_at]
    · simp [initial,BitMachineCompose.init_else _ _ e]
  have a := load_copy M p r O n m v front bits src
  have b1 := run_inner M p r O n m v front src bits.length ran
  have quiet : (machine M p r).queryAt (working M p r n m v src front bits.length c) = none := by
    unfold working; rw [halt]; rfl
  have d := one M p r O (vote M p r O n m v front src bits.length c b halt out) quiet
  have e := erase M p r O n m (b::v) front src bits.length c.stk _ size
  have full := follow M p r O (follow M p r O (follow M p r O a b1) d) e
  simp only [List.nil_append,List.append_nil] at full
  refine widen M p r O full ?_
  unfold roundTime; omega

end

end NPOracle.BitOracleRepeat
