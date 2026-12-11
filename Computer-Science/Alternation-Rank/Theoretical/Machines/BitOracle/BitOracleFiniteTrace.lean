import Theoretical.Machines.BitOracle.BitOracleFiniteInput
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.BitOracleFinite

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitOracleRepeat

noncomputable section

variable (M : Machine) (L : List Bool → Prop) (cut : Nat)

open RawSATBatch ThresholdEncoding

variable (O : List Bool → Bool)

private theorem placed (w : ∀ k, List (M.base.Γ k)) :
    StackPhaseLink.place (phase M) (fun _ => []) w = bank M w := by
  apply StackPhaseLink.place_agrees _ (fun _ _ => Option.some.inj)
  · exact fun _ => rfl
  · rintro (_|k) outside
    · rfl
    · exact False.elim (outside ⟨k,rfl⟩)

theorem core_step (c d : M.base.Cfg) (step : M.step O c = some d) :
    (machine M L cut).step O (image M c) = some (image M d) := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => cases step
  | some l =>
    let reply := O ((w M.queryStack).map M.queryAlphabet)
    have source : TM2.stepAux (BitOracleReplay.instruction M l reply) v w = d := by
      cases e : M.calls l <;>
        simp [BitOracleReplay.instruction,Machine.step,e,FinTM2.step,TM2.step,reply] at step ⊢ <;>
        exact Option.some.inj step
    have sim := StackPhaseLink.code_aux (phase M) (fun _ _ => Option.some.inj) (fun _ => rfl)
      (fun _ => []) (BitOracleReplay.instruction M l reply) v w
    rw [source] at sim
    unfold StackPhaseLink.image at sim
    rw [placed,placed] at sim
    change (if M.calls l then some (TM2.stepAux (StackPhaseLink.code (phase M) (M.resume l reply))
      (v,false) (bank M w)) else some (TM2.stepAux (StackPhaseLink.code (phase M) (M.base.m l))
      (v,false) (bank M w))) = _
    cases e : M.calls l <;> simp only [BitOracleReplay.instruction,e,Bool.false_eq_true,↓reduceIte] at sim ⊢ <;>
      exact congrArg some sim

private theorem same_query (c d : M.base.Cfg) (step : M.step O c = some d) :
    (machine M L cut).queryAt (image M c) = M.queryAt c := by
  obtain ⟨l,v,w⟩ := c
  cases l with
  | none => cases step
  | some l => rfl

theorem short_trace (word : List Bool) (small : word.length < cut) {n : Nat} (tape : Transcript n) (t : Nat) :
    Reports (machine M L cut) O (beforeInput word tape) (t+2) [] (characteristic L word) := by
  let s := beforeInput word tape
  have got := below_cut M L cut word (List.ofFn tape) word.length 0 (M.base.initialState,false)
    small (by omega)
  have eq : List.replicate word.length true ++ false :: (word ++ List.ofFn tape) = s := by
    simp [s,beforeInput,SATQueryCertificate.frame,unary,List.append_assoc]
  rw [eq] at got
  have run := trace_single (ask := (machine M L cut).queryAt) (entry M L cut O s)
  refine ⟨_,run.widen (by omega),got.1,?_⟩
  change List.map id _ = _
  rw [List.map_id]
  exact got.2

theorem long_trace (word : List Bool) (large : cut ≤ word.length) {n : Nat} (tape : Transcript n)
    (t : Nat) (qs : List (List Bool)) (b : Bool) (ran : Reports M O (beforeInput word tape) t qs b) :
    Reports (machine M L cut) O (beforeInput word tape) (t+2) qs b := by
  let A := machine M L cut
  let input := beforeInput word tape
  let tail := List.replicate (word.length-cut) true ++ false :: (word ++ List.ofFn tape)
  have shape : List.replicate cut true ++ tail = input := by
    unfold tail input beforeInput SATQueryCertificate.frame unary
    rw [← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le large]
    simp [List.append_assoc]
  have start := past_cut M L cut tail 0 (M.base.initialState,false)
  rw [Nat.zero_add,shape] at start
  have first := entry M L cut O input
  rw [start] at first
  obtain ⟨c,log,halt,out⟩ := ran
  have enter : TraceWithin (A.step O) A.queryAt (initial A input) (image M (initial M input)) 1 [] :=
    trace_single (ask := A.queryAt) first
  have core := log.map (nextStep := A.step O) (nextAsk := A.queryAt) (image M)
    (core_step M L cut O) (same_query M L cut O)
  let final : Cfg M := TM2.stepAux (instructions M L cut (.inl true)) (c.var,false) (bank M c.stk)
  have leave : TraceWithin (A.step O) A.queryAt (image M c) final 1 [] := by
    obtain ⟨l,v,w⟩ := c
    change l = none at halt
    subst l
    exact trace_single (ask := A.queryAt) rfl
  have full := (enter.follow core).follow leave
  rw [List.nil_append,List.append_nil,show 1+t+1 = t+2 by omega] at full
  refine ⟨final,full,rfl,?_⟩
  have head : (c.stk M.base.k₁).head?.map M.outputAlphabet = some b := by
    rw [← List.head?_map,out]; rfl
  change (final.stk none).map id = [b]
  simp [final,instructions,TM2.stepAux,bank,head]

end

end NPOracle.BitOracleFinite
