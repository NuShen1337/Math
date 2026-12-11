import Theoretical.Machines.BitOracle.BitOracleObserve

namespace NPOracle.BitOracleTag

open Turing StateTransition BitOracleTime BitOracleReplay BitQuerySubstitution
open BitOracleFinite (Code Reg Cfg Tapes bank bits phase pop_eq)
open BitMachineCompose (init_at init_else)

variable (M : Machine) (f : Bool → Bool → Option Bool)

private def emit : Option Bool → Code M
  | none => .halt
  | some b => .push none (fun _ => b) .halt

private def finish (b : Bool) : Code M :=
  .peek (some M.base.k₁) (fun r x => (r.1,(x.map M.outputAlphabet).getD false))
    (.branch Prod.snd (emit M (f b true)) (emit M (f b false)))

private def program : BitOracleFinite.Label M → Code M
  | .inl false => .pop (some M.base.k₀) (fun r x => (r.1,(x.map M.inputAlphabet).getD false))
      (.push none Prod.snd (.load (fun r => (r.1,false)) (.goto fun _ => .inr M.base.main)))
  | .inl true => .pop none (fun r x => (r.1,x.getD false))
      (.branch Prod.snd (finish M f true) (finish M f false))
  | .inr l => StackPhaseLink.code (phase M) (M.base.m l)

/-- Keep the first input bit in a separate stack while running M on
the remaining word. Its only use is to interpret the final answer. -/
noncomputable def machine : Machine :=
  let A := BitOracleFinite.machine M (fun _ => False) 0
  { A with base := { A.base with m := program M f } }

private def tagged (b : Bool) (w : ∀ k, List (M.base.Γ k)) : Tapes M
  | none => [b]
  | some k => w k

private def image (b : Bool) (c : M.base.Cfg) : Cfg M :=
  ⟨some (c.l.elim (.inl true) .inr),(c.var,false),tagged M b c.stk⟩

variable (b : Bool) (O : List Bool → Bool)



private theorem place_other (w v : ∀ k, List (M.base.Γ k)) :
    StackPhaseLink.place (phase M) (tagged M b w) v = tagged M b v := by
  apply StackPhaseLink.place_agrees _ (fun _ _ => Option.some.inj)
  · exact fun _ => rfl
  · rintro (_|k) outside
    · rfl
    · exact False.elim (outside ⟨k,rfl⟩)

private theorem core (c d : M.base.Cfg) (step : M.step O c = some d) :
    (machine M f).step O (image M b c) = some (image M b d) := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => cases step
  | some l =>
    let reply := O ((w M.queryStack).map M.queryAlphabet)
    have source : TM2.stepAux (instruction M l reply) v w = d := by
      cases e : M.calls l <;>
        simp [instruction,Machine.step,e,FinTM2.step,TM2.step,reply] at step ⊢ <;>
        exact Option.some.inj step
    have sim := StackPhaseLink.code_aux (phase M) (fun _ _ => Option.some.inj) (fun _ => rfl)
      (tagged M b w) (instruction M l reply) v w
    rw [source] at sim
    unfold StackPhaseLink.image at sim
    rw [place_other,place_other] at sim
    change (if M.calls l then some (TM2.stepAux (StackPhaseLink.code (phase M) (M.resume l reply))
      (v,false) (tagged M b w)) else some (TM2.stepAux (StackPhaseLink.code (phase M) (M.base.m l))
      (v,false) (tagged M b w))) = _
    cases e : M.calls l <;> simp only [instruction,e,Bool.false_eq_true,↓reduceIte] at sim ⊢ <;>
      exact congrArg some sim

private theorem enter (s : List Bool) :
    (machine M f).step O (initial (machine M f) (b::s)) = some (image M b (initial M s)) := by
  have eq : (initial (machine M f) (b::s)).stk = bits M (b::s) := by
    funext k
    change BitOracleFinite.Stack M at k
    cases k with
    | none => rfl
    | some k =>
      by_cases h : k = M.base.k₀
      · subst k
        exact (init_at (machine M f).base _).trans (init_at M.base _).symm
      · have ne : some k ≠ (machine M f).base.k₀ := fun e => h (Option.some.inj e)
        exact (init_else (machine M f).base _ ne).trans (init_else M.base _ h).symm
  have push : Function.update (bits M s) none [b] = tagged M b (initial M s).stk := by
    funext k
    cases k <;> simp [bits,tagged,bank]
  change some (TM2.stepAux (program M f (.inl false)) (M.base.initialState,false)
    (initial (machine M f) (b::s)).stk) = _
  rw [eq]
  simp only [program,TM2.stepAux]
  erw [pop_eq M b s]
  have read : ((bits M (b::s) (some M.base.k₀)).head?.map M.inputAlphabet).getD false = b := by
    simp [bits,bank,initial,init_at]
  rw [read]
  change some (TM2.Cfg.mk _ _ (Function.update (bits M s) none [b])) = _
  rw [push]
  rfl

private theorem exit (v : M.base.σ) (w : ∀ k, List (M.base.Γ k)) (r : Bool)
    (out : (w M.base.k₁).map M.outputAlphabet = [r]) :
    ∃ d : Cfg M, (machine M f).step O (image M b ⟨none,v,w⟩) = some d ∧
      d.l = none ∧ d.stk none = (f b r).toList := by
  let d := TM2.stepAux (program M f (.inl true)) (v,false) (tagged M b w)
  have read : ((w M.base.k₁).head?.map M.outputAlphabet).getD false = r := by
    rw [← List.head?_map,out]
    rfl
  refine ⟨d,rfl,?_⟩
  have emitted (x : Option Bool) (reg : Reg M) (stack : Tapes M) :
      let c := TM2.stepAux (emit M x) reg (Function.update stack none [])
      c.l = none ∧ c.stk none = x.toList := by
    cases x <;> simp [emit,TM2.stepAux]
  cases b <;> cases r <;> simp [d,program,finish,TM2.stepAux,tagged,read] <;> exact emitted _ _ _

theorem run {u : List Bool} {r : Bool} {p : Nat} (h : Returns M O u [r] p) :
    Returns (machine M f) O (b::u) (f b r).toList (p + 2) := by
  obtain ⟨⟨l,v,w⟩,hr,halt,out⟩ := h
  change l = none at halt
  subst l
  obtain ⟨mid⟩ := map_timed_run _ (core M f b O) hr
  obtain ⟨d,last,done,value⟩ := exit M f b O v w r out
  have pre := EvalsToInTime.trans ((machine M f).step O) 1 p (initial (machine M f) (b::u))
    (image M b (initial M u)) _ ⟨⟨1,enter M f b O u⟩,le_rfl⟩ mid
  have total := EvalsToInTime.trans ((machine M f).step O) _ 1 _ _ (some d) pre ⟨⟨1,last⟩,le_rfl⟩
  refine ⟨d,⟨⟨total.toEvalsTo,total.steps_le_m.trans (by omega)⟩⟩,done,?_⟩
  exact (List.map_id _).trans value

end NPOracle.BitOracleTag
