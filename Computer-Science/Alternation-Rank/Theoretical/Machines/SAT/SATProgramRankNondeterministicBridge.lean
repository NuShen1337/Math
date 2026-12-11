import Theoretical.Machines.SAT.SATProgramRankNondeterministicModel

namespace NPOracle.SATProgramRankNondeterministic

open Turing StateTransition SATQueryCertificate

noncomputable section

private abbrev nativeStep (G : Generator) := (SATProgramRankVerifierTM.machine G).step
private abbrev step (G : Generator) (choice : Option Bool) := TM2.step (instructions G choice)
private abbrev Run (G : Generator) := NondeterministicTime.Run (step G)

private theorem lift_aux (G : Generator) (q : SATProgramRankVerifierTM.Code G) (r : Register G)
    (t : SATProgramRankVerifierTM.Tapes G) :
    TM2.stepAux (lift G q) r t = embed G (TM2.stepAux q r t) := by
  induction q generalizing r t with
  | push k f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f yes no ih₁ ih₂ =>
    cases h : f r with
    | false => simpa only [lift,TM2.stepAux,h,Bool.cond_false] using ih₂ r t
    | true => simpa only [lift,TM2.stepAux,h,Bool.cond_true] using ih₁ r t
  | goto f => rfl
  | halt => rfl

private theorem step_embed (G : Generator) (choice : Option Bool) (c : SATProgramRankVerifierTM.Cfg G) :
    step G choice (embed G c) = (nativeStep G c).map (embed G) := by
  obtain ⟨l,r,t⟩ := c
  cases l with
  | none => rfl
  | some l =>
    change some (TM2.stepAux (lift G (SATProgramRankVerifierTM.instructions G l)) r t) = _
    rw [lift_aux]
    rfl

private theorem one_guess (G : Generator) (raw witness : List Bool) (bit : Bool) :
    step G (some bit) (guessing G raw witness) = some (guessing G raw (bit::witness)) := by
  unfold guessing step
  simp [TM2.step,TM2.stepAux,instructions,SATProgramRankVerifierTM.saved]
  funext k
  rcases k with (k|k)
  · cases k <;> rename_i b <;> cases b <;> rfl
  · rfl

private theorem start_verify (G : Generator) (raw witness : List Bool) :
    step G none (guessing G raw witness) = some (embed G (SATProgramRankVerifierTM.start G raw witness)) := rfl

theorem machine_start (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) (raw : List Bool) :
    (machine G work).start raw = guessing G raw [] := by
  change initList (base G) (raw.map (Equiv.refl Bool).symm) = guessing G raw []
  have same : raw.map (Equiv.refl Bool).symm = raw := List.map_id raw
  refine (congrArg (fun b : List Bool => initList (base G) b) same).trans ?_
  unfold initList guessing
  congr
  funext k
  rcases k with (k|k)
  · cases k <;> rename_i b <;> cases b <;> rfl
  · rfl

private theorem guess_bits (G : Generator) (raw bits acc : List Bool) :
    Run G (guessing G raw acc) bits.length (guessing G raw (bits.reverse++acc)) := by
  induction bits generalizing acc with
  | nil => exact .refl _
  | cons b bits ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons] using
      NondeterministicTime.Run.step (some b) (one_guess G raw acc b) (ih (b::acc))

private theorem then_run (G : Generator) {a b c : Cfg G} {m n : Nat} (h : Run G a m b) (g : Run G b n c) :
    Run G a (m+n) c := by
  induction h with
  | refl => simpa using g
  | step choice move tail ih => simpa only [Nat.add_right_comm] using NondeterministicTime.Run.step choice move (ih g)

private theorem native_to_run (G : Generator) (steps : Nat) {a b : SATProgramRankVerifierTM.Cfg G}
    (h : (flip bind (nativeStep G))^[steps] (some a) = some b) : Run G (embed G a) steps (embed G b) := by
  induction steps generalizing a with
  | zero =>
    change some a = some b at h
    obtain rfl := Option.some.inj h
    exact .refl _
  | succ steps ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind (nativeStep G))^[steps] (nativeStep G a) = some b at h
    cases move : nativeStep G a with
    | none =>
      have e : (flip bind (nativeStep G))^[steps] none = none :=
        Function.iterate_fixed (f := flip bind (nativeStep G)) (x := none) rfl steps
      rw [move,e] at h
      cases h
    | some c =>
      rw [move] at h
      exact .step none (by rw [step_embed,move]; rfl) (ih h)

private theorem reach_native (G : Generator) {a : SATProgramRankVerifierTM.Cfg G} {b : Cfg G} {n : Nat}
    (path : Run G (embed G a) n b) :
    ∃ c, (flip bind (nativeStep G))^[n] (some a) = some c ∧ b = embed G c := by
  generalize eq : embed G a = current at path
  induction path generalizing a with
  | refl current => exact ⟨a,rfl,eq.symm⟩
  | step choice move tail ih =>
    rw [← eq,step_embed] at move
    cases en : nativeStep G a with
    | none => rw [en] at move; cases move
    | some d =>
      have e : _ = _ := move
      rw [en] at e
      obtain ⟨c,det,final⟩ := ih (Option.some.inj e)
      refine ⟨c,?_,final⟩
      rw [Function.iterate_succ_apply]
      change (flip bind (nativeStep G))^[_] (nativeStep G a) = some c
      rw [en]
      exact det

private theorem guess_suffix (G : Generator) {raw witness : List Bool} {c : Cfg G} {n : Nat}
    (path : Run G (guessing G raw witness) n c) (halt : c.l = none) :
    ∃ w k, Run G (embed G (SATProgramRankVerifierTM.start G raw w)) k c := by
  generalize eq : guessing G raw witness = x at path
  induction path generalizing witness with
  | refl x =>
    rw [← eq] at halt
    cases halt
  | step choice move tail ih =>
    rw [← eq] at move
    cases choice with
    | none =>
      rw [start_verify] at move
      obtain rfl := Option.some.inj move
      exact ⟨witness,_,tail⟩
    | some b =>
      rw [one_guess] at move
      exact ih halt (Option.some.inj move)

private theorem no_native_step (G : Generator) (c : SATProgramRankVerifierTM.Cfg G) (halt : c.l = none) :
    nativeStep G c = none := by
  obtain ⟨l,r,t⟩ := c
  cases l with | none => rfl | some l => cases halt

/-- Add the real nondeterministic witness-writing steps to an accepting
verification. The witness is guessed in reverse order onto its own tape. -/
theorem accepts_of_verifier (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k))
    (raw witness : List Bool) (verifierTime total : Nat) (fit : witness.length+1+verifierTime ≤ total)
    (c : SATProgramRankVerifierTM.Cfg G) (halts : c.l = none) (yes : SATProgramRankVerifierTM.verdict c.var = true)
    (ran : Nonempty (EvalsToInTime (nativeStep G) (SATProgramRankVerifierTM.start G raw witness) (some c) verifierTime)) :
    (machine G work).acceptsWithin raw total := by
  obtain ⟨actual⟩ := ran
  have chosen := guess_bits G raw witness.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at chosen
  have entered := NondeterministicTime.Run.step none (start_verify G raw witness)
    (native_to_run G actual.steps actual.evals_in_steps)
  have whole := then_run G chosen entered
  rw [← Nat.add_assoc] at whole
  refine ⟨embed G c,witness.length+actual.steps+1,?_,by have := actual.steps_le_m; omega,?_,yes⟩
  · rw [machine_start]
    exact whole
  · change c.l.map some = none
    rw [halts]
    rfl

/-- Every accepting run contains a single guessed witness and a terminal
run of the deterministic three-stage checker on that witness. -/
theorem verifier_of_accepts (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k))
    (raw : List Bool) {clock : Nat} (yes : (machine G work).acceptsWithin raw clock) :
    ∃ witness c, c.l = none ∧ SATProgramRankVerifierTM.verdict c.var = true ∧
      c ∈ StateTransition.eval (nativeStep G) (SATProgramRankVerifierTM.start G raw witness) := by
  obtain ⟨c,n,ran,_,halt,accept⟩ := yes
  rw [machine_start] at ran
  obtain ⟨wit,steps,tail⟩ := guess_suffix G ran halt
  obtain ⟨r,det,e⟩ := reach_native G tail
  have stopped : r.l = none := by
    rw [e] at halt
    change r.l.map some = none at halt
    cases s : r.l with
    | none => rfl
    | some _ => rw [s] at halt; cases halt
  change SATProgramRankVerifierTM.verdict c.var = true at accept
  rw [e] at accept
  exact ⟨wit,r,stopped,accept,
    mem_eval.mpr ⟨reaches_of_evalsTo _ ⟨steps,det⟩,no_native_step G r stopped⟩⟩

end

end NPOracle.SATProgramRankNondeterministic
