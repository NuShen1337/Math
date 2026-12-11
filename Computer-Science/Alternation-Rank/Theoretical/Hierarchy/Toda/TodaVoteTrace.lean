import Theoretical.Hierarchy.Toda.TodaVoteOutput

namespace NPOracle.TodaVote.Output

open Turing BitOracleTime TodaExistential.Timed.CountAccess

attribute [local instance] FinTM2.kDecidableEq

variable (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (O : List Bool → List Bool)

open BitMachineCompose (init_at init_else halt_at)

private def im (xs : List Bool) (a : M.Cfg) : Cfg M :=
  ⟨some (a.l.elim (.inl .reverse) .inr),(a.var,none,false),bank M a.stk xs []⟩

private theorem image_eq (xs : List Bool) (a : M.Cfg) :
    StackPhaseLink.image (phase M) (bank M (fun _ => []) xs []) a = im M xs a := by
  unfold im StackPhaseLink.image
  refine congrArg (TM2.Cfg.mk _ _) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ => Sum.inl.inj)
  · exact fun _ => rfl
  · rintro (k|k) h
    · exact False.elim (h ⟨k,rfl⟩)
    · cases k <;> rfl

private theorem silent (xs : List Bool) {a b : M.Cfg} {ticks : Nat}
    (run : Nonempty (StateTransition.EvalsToInTime M.step a (some b) ticks)) :
    Runs M input O (im M xs a) (im M xs b) ticks [] := by
  refine TraceWithin.map (im M xs) ?_ ?_ (TraceWithin.of_ordinary_run run)
  · intro c d step
    have e : (machine M input).step O (im M xs c) =
        (machine M input).toFinTM2.step (im M xs c) := by
      obtain ⟨tag,v,t⟩ := c
      cases tag <;> rfl
    rw [e,← image_eq,← image_eq]
    exact StackPhaseLink.embed_step (phase M) (fun _ _ => Sum.inl.inj) (fun _ => rfl)
      _ M.m (machine M input).m (fun _ => rfl) step
  · rintro ⟨tag,v,t⟩ _ _
    cases tag <;> rfl

private theorem init (w : List Bool) :
    initList (machine M input).toFinTM2 (w.map input.symm) =
      stage M .call M.initialState (initList M (w.map input.symm)).stk [] [] false := by
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k
  change Stack M at k
  cases k with
  | inl k =>
    by_cases e : k = M.k₀
    · subst k
      exact (init_at (machine M input).toFinTM2 _).trans (init_at M _).symm
    · have ne : Sum.inl k ≠ (machine M input).k₀ := fun eq => e (Sum.inl.inj eq)
      exact (init_else (machine M input).toFinTM2 _ ne).trans (init_else M _ e).symm
  | inr k => cases k <;> rfl

private theorem first (w : List Bool) :
    Runs M input O (initList (machine M input).toFinTM2 (w.map input.symm))
      (im M (O w) (initList M (w.map input.symm))) 1 [w] := by
  let t := (initList M (w.map input.symm)).stk
  let a := stage M .call M.initialState t [] [] false
  have val : (t M.k₀).map input = w := by simp [t,init_at,Function.comp_def]
  have eq : asked (machine M input) a = some w := congrArg some val
  have step : (machine M input).step O a = some (im M (O w) (initList M (w.map input.symm))) := by
    change some (TM2.Cfg.mk (some (Sum.inr M.main : Label M)) (M.initialState,none,false)
      (Function.update (bank M t [] []) (.inr false)
        ((O ((t M.k₀).map input)).map (Equiv.refl Bool).symm))) = _
    rw [val,rawStack]
    simp only [Equiv.refl_symm,Equiv.coe_refl,List.map_id]
    rfl
  have h := trace_single (ask := asked (machine M input)) step
  rw [eq] at h
  rw [init]
  exact h

theorem trace (w : List Bool) (marks : List (M.Γ M.k₁)) (ticks : Nat)
    (run : TM2OutputsInTime M (w.map input.symm) (some marks) ticks) :
    ∃ d : Cfg M, Runs M input O (initList (machine M input).toFinTM2 (w.map input.symm)) d
      (1+ticks+((O w).length+1+(marks.length+1))) [w] ∧
      d.l = none ∧ d.stk (.inr false) = [read (BitOracleCount.decode (O w)) marks.length] := by
  let d := haltList M marks
  have mid := silent M input O (O w) (a := initList M (w.map input.symm)) (b := d) (ticks := ticks) ⟨run⟩
  obtain ⟨z,last,halt,out⟩ := extract M input O d.var d.stk (O w)
  rw [show d.stk M.k₁ = marks from halt_at M _] at last out
  exact ⟨z,((first M input O w).follow mid).follow last,halt,out⟩

end NPOracle.TodaVote.Output
