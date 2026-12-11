import Theoretical.Hierarchy.Advice.RandomQueryInput

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

open BitMachineCompose

def gathering (src bits rev : List Bool) (n j : Nat) (v : Reg G) : Cfg G p q :=
  ⟨some (.inl .gather),v,banks G (haltList G.machine (bits.map (cast G.outputBool.symm))).stk
    src rev [] [] (pool n n 0) (seed j)⟩

private theorem map_cast {A : Type} (eq : A = Bool) (xs : List Bool) :
    xs.map (cast eq.symm) = cast (congrArg List eq.symm) xs := by
  cases eq; exact List.map_id _

private theorem run_core (bits src : List Bool) (n : Nat) :
    RunsIn G p q (genCfg G p q src n (initList G.machine (bits.map (cast G.inputBool.symm))))
      (gathering G p q src (G.generate bits) [] n 0 (.inl G.machine.initialState))
      (G.clock.eval bits.length) := by
  let t := banks G (fun _ => []) src [] [] [] (pool n n 0) (seed 0)
  have inj : Function.Injective (core G p q).slot := fun _ _ => Sum.inl.inj
  have image (c : G.machine.Cfg) : StackPhaseLink.image (core G p q) t c = genCfg G p q src n c := by
    refine congrArg (TM2.Cfg.mk _ (.inl c.var : Reg G)) ?_
    apply StackPhaseLink.place_agrees _ inj
    · exact fun _ => rfl
    · rintro (k|(a|⟨b,s⟩)) outside
      · exact False.elim (outside ⟨k,rfl⟩)
      · cases a <;> rfl
      · cases b <;> rfl
  have run := StackPhaseLink.embed_run (core G p q) inj (fun _ => rfl) t
    G.machine.m (instructions G p q) (fun _ => rfl) (G.runs bits)
  change RunsIn G p q _ (genCfg G p q src n
    (haltList G.machine ((G.generate bits).map (cast G.outputBool.symm)))) _
  rw [map_cast G.inputBool,map_cast G.outputBool,← image,← image]
  exact run

local macro "gather_step" gg:ident : tactic =>
  `(tactic| simp [machine,FinTM2.step,TM2.step,instructions,gathering,startRight,config,banks,jump,readReg,bit,
      port,wordTape,sched,TM2.stepAux,Function.update,seed,List.replicate_succ,halt_at] <;>
    congr 2 <;> funext k <;> rcases k with k|(a|⟨b,(u|s)⟩) <;>
      first
      | rfl
      | cases a <;> rfl
      | cases b <;> rfl
      | cases b <;> cases u <;> first | rfl | simp [Function.update,banks,seed,List.replicate_succ]
      | (by_cases h : k = ($gg).machine.k₁
         · subst k; simp [banks,Function.update,halt_at]
         · simp [banks,Function.update,h,halt_else _ _ h]))

private theorem gather (src bits rev : List Bool) (n j : Nat) (v : Reg G) :
    RunsIn G p q (gathering G p q src bits rev n j v)
      (startRight G p q src (bits.reverse ++ rev) n (j+bits.length)) (bits.length+1) := by
  induction bits generalizing rev j v with
  | nil => apply one; gather_step G
  | cons b bits ih =>
    have step : (machine G p q).step (gathering G p q src (b::bits) rev n j v) =
        some (gathering G p q src bits (b::rev) n (j+1) (.inr none)) := by gather_step G
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show j+(bits.length+1) = j+1+bits.length by omega]
    exact widen G p q (follow G p q (one G p q step) (ih _ _ _)) (by omega)

theorem build_query (data src : List Bool) (n : Nat) :
    let query := G.generate data
    RunsIn G p q (genCfg G p q src n (initList G.machine (data.map (cast G.inputBool.symm))))
      (taking G p q src query.reverse [] n query.length (q.eval query.length))
      (G.clock.eval data.length + (query.length+1) + (UnaryScheduleTM.timeBound (second q)).eval query.length) := by
  let query := G.generate data
  have run := gather G p q src query [] n 0 (.inl G.machine.initialState)
  rw [List.append_nil,Nat.zero_add] at run
  exact follow G p q (follow G p q (run_core G p q data src n) run)
    (second_schedule G p q src query.reverse n query.length)

end

end NPOracle.RandomQuery
