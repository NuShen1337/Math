import Theoretical.Rank.RankBranchGuess

namespace NPOracle.NondeterministicTime.Branch

open Turing StateTransition TodaExistential.Timed Segment

variable (A B : Verifier)

open BitMachineCompose (init_at init_else init_empty)
attribute [local instance] FinTM2.kDecidableEq

theorem initial (x : List Bool) :
    (machine A B).start x = enter A B (initList A.tm (x.map A.input.symm)) := by
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k
  change Stack A B at k
  cases k with
  | inl k =>
    by_cases h : k = A.tm.k₀
    · subst k
      exact (init_at (machine A B).base _).trans (init_at A.tm _).symm
    · have ne : Sum.inl k ≠ (machine A B).base.k₀ := fun e => h (Sum.inl.inj e)
      exact (init_else (machine A B).base _ ne).trans (init_else A.tm _ h).symm
  | inr k => rfl

private theorem top (c : A.tm.Cfg) :
    enter A B c = StackPhaseLink.image (front A B) (fun _ => []) c := by
  symm
  refine congrArg (TM2.Cfg.mk _ _) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ => Sum.inl.inj)
  · exact fun _ => rfl
  · rintro (k|k) h
    · exact False.elim (h ⟨k,rfl⟩)
    · rfl

private theorem bottom (t : Work A) (c : B.tm.Cfg) :
    check A B t c = StackPhaseLink.image (back A B) (bank A B t (fun _ => [])) c := by
  symm
  refine congrArg (TM2.Cfg.mk _ _) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ => Sum.inr.inj)
  · exact fun _ => rfl
  · rintro (k|k) h
    · rfl
    · exact False.elim (h ⟨k,rfl⟩)

theorem prefix_run {x : List Bool} {c : A.tm.Cfg} {ticks : Nat}
    (r : Nonempty (EvalsToInTime A.tm.step (initList A.tm (x.map A.input.symm)) (some c) ticks))
    (halt : c.l = none) (state : c.var = A.tm.initialState) (xs : List Bool)
    (out : c.stk A.tm.k₁ = xs.map A.output.symm) :
    Forced (machine A B) ((machine A B).start x) (stage A B c.stk .guess xs []) ticks := by
  have e : enter A B c = stage A B c.stk .guess xs [] := by
    unfold enter stage source dest
    rw [halt,state,← out,Function.update_eq_self]
    have blank : (initList B.tm []).stk = fun _ => [] := funext (init_empty B.tm)
    rw [List.map_nil,blank]
    rfl
  rw [initial,← e]
  refine Forced.map (M := machine A B) false (enter A B) ?_ r
  intro u v step i
  rw [top,top]
  exact StackPhaseLink.embed_step (front A B) (fun _ _ => Sum.inl.inj) (fun _ => rfl)
    _ A.tm.m ((machine A B).instructions i) (fun _ => rfl) step

theorem verify_run (t : Work A) {n ticks : Nat} {x : List Bool} {y : Transcript n} {b : Bool}
    (r : B.Runs ticks x y b) :
    ∃ d : (machine A B).Config,
      Forced (machine A B) (check A B t (B.start x y)) d (ticks+1) ∧
      d.l = none ∧ (machine A B).accept d.var = b := by
  obtain ⟨c,run,done,ans⟩ := r
  have mid : Forced (machine A B) (check A B t (B.start x y)) (check A B t c) ticks := by
    refine Forced.map (M := machine A B) false (check A B t) ?_ run
    intro u v step i
    rw [bottom,bottom]
    exact StackPhaseLink.embed_step (back A B) (fun _ _ => Sum.inr.inj) (fun _ => rfl)
      _ B.tm.m ((machine A B).instructions i) (fun _ => rfl) step
  let d : Cfg A B := ⟨none,.inr (.inr (some b)),bank A B t c.stk⟩
  refine ⟨d,mid.join (Forced.one false ?_),rfl,rfl⟩
  intro i
  unfold check
  rw [done]
  change some (TM2.stepAux (control A B i .report) (.inr (.inl c.var))
    (bank A B t c.stk)) = some d
  simp only [control,TM2.stepAux,bank,ans,List.head?_cons,Option.map_some,Equiv.apply_symm_apply]
  rfl

end NPOracle.NondeterministicTime.Branch
