import Theoretical.Machines.BitOracle.BitBatchSubstitutionModel
import Theoretical.Machines.BitOracle.BitQuerySubstitution
import Theoretical.Machines.BitOracle.BitOracleTrace
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.BitQuerySubstitution

open Turing Polynomial BitOracleTime BitOracleReplace

variable {M B : Source} {O : List Bool → Bool} {T : List Bool → List Bool} {q : Polynomial Nat}

private theorem embed_call (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    {a b : B.base.Cfg} (h : B.step O a = some b) :
    (substitute M B).queryAt (queryImage M (layout B) l r t a) = B.queryAt a := by
  obtain ⟨tag,reg,tapes⟩ := a
  cases tag with
  | none => cases h
  | some v =>
    let P := queryPhase M (layout B) l r
    let frame := (queryImage M (layout B) l r t ⟨some v,reg,tapes⟩).stk
    have here : frame (P.slot B.queryStack) = tapes B.queryStack :=
      StackPhaseLink.place_here P (query_inj l r) _ tapes B.queryStack
    change (if B.calls v then some ((frame (P.slot B.queryStack)).map B.queryAlphabet) else none) =
      (if B.calls v then some ((tapes B.queryStack).map B.queryAlphabet) else none)
    rw [here]

private theorem silent_copy (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    (ask : M.calls l = true) :
    TraceWithin ((substitute M B).step O) (substitute M B).queryAt
      (mainImage M (layout B) ⟨some l,r,t⟩)
      (queryImage M (layout B) l r t (initList B.base (((t M.queryStack).map M.queryAlphabet).map B.inputAlphabet.symm)))
      (1+2*((t M.queryStack).length+1)) [] := by
  let S := substitute M B
  let δ := fun c : S.base.Cfg => if S.queryAt c = none then S.step O c else none
  have no (u : Labels M (layout B)) (v : Register M (layout B))
      (w : ∀ k, List (Alphabet M (layout B) k)) (hc : calls (layout B) u = false) :
      δ ⟨some u,v,w⟩ = (machine M (layout B)).step id ⟨some u,v,w⟩ := by
    have empty : S.queryAt ⟨some u,v,w⟩ = none := by
      change (if calls (layout B) u then some _ else none) = none
      rw [ite_eq_right (by simp [hc])]
    exact (ite_eq_left empty).trans (quiet u v w hc)
  have copy := snapshot_via M (layout B) (oracle := id) (δ := δ) no l r t ask
  have good (x y : S.base.Cfg) (h : δ x = some y) : S.step O x = some y ∧ S.queryAt x = none := by
    unfold δ at h
    split at h
    · exact ⟨h,by assumption⟩
    · cases h
  exact TraceWithin.map id (fun a b h => (good a b h).1) (fun a b h => (good a b h).2)
    (TraceWithin.of_ordinary_run copy)

private theorem simulate_trace (ans : TracedAnswers B O T q) {L : List Bool → Prop}
    (eq : ∀ w, characteristic L w = O (T w))
    {a b : M.base.Cfg} (h : M.step (characteristic L) a = some b) :
    TraceWithin ((substitute M B).step O) (substitute M B).queryAt
      (mainImage M (layout B) a) (mainImage M (layout B) b)
      ((stepClock q).eval (a.stk M.queryStack).length) ((M.queryAt a).toList.map T) := by
  obtain ⟨tag,r,t⟩ := a
  cases tag with
  | none => cases h
  | some l =>
    cases ask : M.calls l with
    | false =>
      have step := (quiet (M := M) (B := B) (oracle := O) (.main l) (.inl r)
        (StackPhaseLink.place (mainPhase M (layout B)) (fun _ => []) t) rfl).trans
        (plain_step L l r t ask h)
      have empty : M.queryAt ⟨some l,r,t⟩ = none := by simp [Machine.queryAt,ask]
      rw [empty]
      exact (trace_single (ask := (substitute M B).queryAt) step).widen
        (by simp only [stepClock,eval_add,eval_mul,eval_X,eval_C]; omega)
    | true =>
      let _ := M.base.kDecidableEq
      let raw := (t M.queryStack).map M.queryAlphabet
      let bit := O (T raw)
      have next : TM2.stepAux (M.resume l bit) r t = b := by
        apply Option.some.inj
        simpa only [Machine.step,ask,ite_true,raw,bit,eq] using! h
      have copy := silent_copy (B := B) (O := O) l r t ask
      have run := TraceWithin.map (nextStep := (substitute M B).step O)
        (nextAsk := (substitute M B).queryAt) (queryImage M (layout B) l r t)
        (fun _ _ => embed l r t) (fun _ _ => embed_call l r t) (ans raw)
      let last := queryImage M (layout B) l r t (haltList B.base [B.outputAlphabet.symm bit])
      have pop := (quiet (M := M) (B := B) (oracle := O) (.answer l r) last.var last.stk rfl).trans
        (pop_answer (Q := layout B) l r t bit)
      have seq := (copy.follow run).follow (trace_single (ask := (substitute M B).queryAt) pop)
      rw [next] at seq
      have call : M.queryAt ⟨some l,r,t⟩ = some raw := by simp [Machine.queryAt,ask,raw]
      rw [call]
      exact seq.widen (by simp only [stepClock,raw,List.length_map,eval_add,eval_mul,eval_X,eval_C]; omega)

private theorem trace_steps (ans : TracedAnswers B O T q) {L : List Bool → Prop}
    (eq : ∀ w, characteristic L w = O (T w))
    {a b : M.base.Cfg} {n : Nat} {qs : List (List Bool)} (cap : Nat)
    (path : Trace (M.step (characteristic L)) M.queryAt a b n qs)
    (room : ∀ k, (a.stk k).length+n*pushBound M ≤ cap) :
    TraceWithin ((substitute M B).step O) (substitute M B).queryAt
      (mainImage M (layout B) a) (mainImage M (layout B) b)
      (n*(stepClock q).eval cap) (qs.map T) := by
  induction path with
  | refl => exact ⟨0,Nat.zero_le _,.refl _⟩
  | @next a c b n qs h _ ih =>
    have still (k : M.base.K) : (c.stk k).length+n*pushBound M ≤ cap := by
      have bound := room k
      have localBound := source_step_length h k
      rw [Nat.succ_mul] at bound
      omega
    have length : (a.stk M.queryStack).length ≤ cap := (Nat.le_add_right _ _).trans (room M.queryStack)
    have first := (simulate_trace ans eq h).widen (RawSATBatch.nat_polynomial_eval_monotone _ length)
    rw [List.map_append,Nat.succ_mul,Nat.add_comm (n * _)]
    exact first.follow (ih still)

private theorem replay_language (ans : TracedAnswers B O T q) {L : List Bool → Prop}
    (eq : ∀ w, characteristic L w = O (T w)) {raw out : List Bool} {n : Nat}
    {inputSize p : Polynomial Nat} (size : raw.length = inputSize.eval n) {qs : List (List Bool)}
    (orig : TracedReturns M (characteristic L) raw out (p.eval n) qs) :
    TracedReturns (substitute M B) O raw out ((clock M inputSize p q).eval n) (qs.map T) := by
  obtain ⟨c,⟨nsteps,nle,path⟩,stop,output⟩ := orig
  let input := raw.map M.inputAlphabet.symm
  let cap := raw.length + p.eval n * pushBound M
  have room (k : M.base.K) : ((initList M.base input).stk k).length+nsteps*pushBound M ≤ cap := by
    have init : ((initList M.base input).stk k).length ≤ raw.length := by
      by_cases e : k = M.base.k₀
      · subst k
        rw [BitMachineCompose.init_at]
        simp [input]
      · rw [BitMachineCompose.init_else _ _ e]
        exact Nat.zero_le _
    exact Nat.add_le_add init (Nat.mul_le_mul_right _ nle)
  have copy := trace_steps ans eq cap path room
  let last := mainImage M (layout B) c
  have stopStep : (substitute M B).step O last = some (finish M (layout B) c) := by
    have label : last.l = some .finish := by simp [last,mainImage,StackPhaseLink.image,stop,mainPhase]
    have eq : (substitute M B).step O last = (machine M (layout B)).step id last := by
      generalize last = u at label ⊢
      obtain ⟨l,r,t⟩ := u
      change l = some .finish at label
      subst l
      exact quiet _ _ _ rfl
    exact eq.trans (finish_step M _ id c stop)
  have endStep := trace_single (ask := (substitute M B).queryAt) stopStep
  have no : (substitute M B).queryAt last = none := by
    change (substitute M B).queryAt (mainImage M (layout B) c) = none
    simp [Machine.queryAt,mainImage,StackPhaseLink.image,mainPhase,stop,substitute,calls]
  rw [no,Option.toList_none] at endStep
  have ran := copy.follow endStep
  rw [List.append_nil] at ran
  have cost : nsteps*(stepClock q).eval cap+1 ≤ (clock M inputSize p q).eval n := by
    simp only [clock,eval_add,eval_mul,eval_comp,eval_C,← size,cap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ nle) _
  refine ⟨finish M (layout B) c, ?_, rfl, ?_⟩
  · change TraceWithin _ _ (initList (machine M (layout B)).toFinTM2 input) _ _ _
    rw [← start]
    exact ran.widen cost
  · have tapes : (finish M (layout B) c).stk (.inl M.base.k₁) = c.stk M.base.k₁ :=
      StackPhaseLink.place_here (mainPhase M _) main_inj (fun _ => []) c.stk M.base.k₁
    change ((finish M (layout B) c).stk (.inl M.base.k₁)).map M.outputAlphabet = out
    rw [tapes]
    exact output

theorem replay_trace (ans : TracedAnswers B O T q) {raw out : List Bool} {n : Nat}
    {inputSize p : Polynomial Nat} (size : raw.length = inputSize.eval n) {qs : List (List Bool)}
    (orig : TracedReturns M (O ∘ T) raw out (p.eval n) qs) :
    TracedReturns (substitute M B) O raw out ((clock M inputSize p q).eval n) (qs.map T) := by
  let L := fun w => O (T w) = true
  have eq (w : List Bool) : characteristic L w = O (T w) := by
    rw [Bool.eq_iff_iff]
    exact @decide_eq_true_iff (L w) (Classical.propDecidable _)
  have e : characteristic L = O ∘ T := funext eq
  rw [← e] at orig
  exact replay_language ans eq size orig

end NPOracle.BitQuerySubstitution
