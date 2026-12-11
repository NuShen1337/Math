import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel
import Theoretical.Machines.BitOracle.BitOracleReplaceTime

namespace NPOracle.BitQuerySubstitution

open Turing StateTransition Polynomial BitOracleTime BitOracleReplace

variable {M B : Source} {oracle : List Bool → Bool} {language : List Bool → Prop} {q : Polynomial Nat}

theorem quiet (l : Labels M (layout B)) (r : Register M (layout B))
    (t : ∀ k, List (Alphabet M (layout B) k)) (h : calls (layout B) l = false) :
    (substitute M B).step oracle ⟨some l,r,t⟩ =
      (machine M (layout B)).step id ⟨some l,r,t⟩ := by
  rw [ordinary (l := l) rfl h]
  change (if calls (layout B) l then _ else _) = _
  simp only [h, Bool.false_eq_true, ite_false]


theorem embed (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    {a b : B.base.Cfg} (h : B.step oracle a = some b) :
    (substitute M B).step oracle (queryImage M (layout B) l r t a) =
      some (queryImage M (layout B) l r t b) := by
  let _ := B.base.kDecidableEq
  obtain ⟨tag,reg,tapes⟩ := a
  cases tag with
  | none => cases h
  | some v =>
    let P := queryPhase M (layout B) l r
    let frame := frozen M (layout B) t
    let a : B.base.Cfg := ⟨some v,reg,tapes⟩
    change (substitute M B).step oracle (StackPhaseLink.image P frame a) = some (StackPhaseLink.image P frame b)
    cases ask : B.calls v with
    | false =>
      have step : B.base.step a = some b := by
        simpa only [a, Machine.step, ask, Bool.false_eq_true, ite_false] using h
      have transfer := StackPhaseLink.embed_step P (query_inj l r) (fun _ => rfl)
        frame B.base.m (instructions M (layout B)) (fun _ => rfl) step
      refine (quiet (M := M) (B := B) (.query l r v) (P.save reg) (StackPhaseLink.place P frame tapes) ask).trans ?_
      exact (ordinary (M := M) (Q := layout B) (a := StackPhaseLink.image P frame a)
        (l := .query l r v) rfl ask).trans transfer
    | true =>
      let bit := oracle ((tapes B.queryStack).map B.queryAlphabet)
      have next : TM2.stepAux (B.resume v bit) reg tapes = b := by
        apply Option.some.inj
        simpa only [bit, Machine.step, ask, ite_true] using! h
      have here : StackPhaseLink.place P frame tapes (P.slot B.queryStack) = tapes B.queryStack :=
        StackPhaseLink.place_here P (query_inj l r) frame tapes B.queryStack
      change (if B.calls v then some (TM2.stepAux (StackPhaseLink.code P (B.resume v
        (oracle ((StackPhaseLink.place P frame tapes (P.slot B.queryStack)).map B.queryAlphabet))))
          (P.save reg) (StackPhaseLink.place P frame tapes)) else _) = _
      erw [ite_eq_left ask, here, StackPhaseLink.code_aux P (query_inj l r) (fun _ => rfl)]
      exact congrArg (fun c => some (StackPhaseLink.image P frame c)) next

theorem simulate (ans : Answers B oracle language q) {a b : M.base.Cfg}
    (h : M.step (characteristic language) a = some b) :
    Segment ((substitute M B).step oracle) (mainImage M (layout B) a) (mainImage M (layout B) b)
      ((stepClock q).eval (a.stk M.queryStack).length) := by
  obtain ⟨tag,r,t⟩ := a
  cases tag with
  | none => cases h
  | some l =>
    cases ask : M.calls l with
    | false =>
      have step := (quiet (M := M) (B := B) (oracle := oracle) (.main l) (.inl r)
        (StackPhaseLink.place (mainPhase M (layout B)) (fun _ => []) t) rfl).trans
        (plain_step language l r t ask h)
      exact Segment.extend (Segment.single step)
        (by simp only [stepClock,eval_add,eval_mul,eval_X,eval_C]; omega)
    | true =>
      let _ := M.base.kDecidableEq
      let raw := (t M.queryStack).map M.queryAlphabet
      let bit := characteristic language raw
      have next : TM2.stepAux (M.resume l bit) r t = b := by
        apply Option.some.inj
        simpa only [Machine.step,ask,ite_true,raw,bit] using! h
      have copy := snapshot_via M (layout B) (oracle := id) (δ := (substitute M B).step oracle)
        quiet l r t ask
      have run := map_timed_run (g := (substitute M B).step oracle) (queryImage M (layout B) l r t)
        (fun _ _ => embed l r t) (ans raw)
      let last := queryImage M (layout B) l r t (haltList B.base [B.outputAlphabet.symm bit])
      have pop := (quiet (M := M) (B := B) (oracle := oracle) (.answer l r) last.var last.stk rfl).trans
        (pop_answer (Q := layout B) l r t bit)
      have seq := Segment.join (Segment.join copy run) (Segment.single pop)
      rw [next] at seq
      exact Segment.extend seq (by simp only [stepClock,raw,List.length_map,eval_add,eval_mul,eval_X,eval_C]; omega)

noncomputable def clock (M : Source) (inputSize p q : Polynomial Nat) :=
  p * (stepClock q).comp (inputSize + p * C (pushBound M)) + C 1

theorem replay (ans : Answers B oracle language q) {raw out : List Bool} {n : Nat}
    {inputSize p : Polynomial Nat} (size : raw.length = inputSize.eval n)
    (orig : Returns M (characteristic language) raw out (p.eval n)) :
    Returns (substitute M B) oracle raw out ((clock M inputSize p q).eval n) := by
  obtain ⟨c,⟨run⟩,stop,output⟩ := orig
  let input := raw.map M.inputAlphabet.symm
  let cap := raw.length + p.eval n * pushBound M
  have room (k : M.base.K) : ((initList M.base input).stk k).length+run.steps*pushBound M ≤ cap := by
    have init : ((initList M.base input).stk k).length ≤ raw.length := by
      by_cases e : k = M.base.k₀
      · subst k
        rw [BitMachineCompose.init_at]
        simp [input]
      · rw [BitMachineCompose.init_else _ _ e]
        exact Nat.zero_le _
    exact Nat.add_le_add init (Nat.mul_le_mul_right _ run.steps_le_m)
  have copy := replay_via (M := M) (Q := layout B) (q := q) (language := language)
    (δ := (substitute M B).step oracle) (simulate ans) cap run.steps room run.evals_in_steps
  let last := mainImage M (layout B) c
  have stopStep : (substitute M B).step oracle last = some (finish M (layout B) c) := by
    have label : last.l = some .finish := by simp [last,mainImage,StackPhaseLink.image,stop,mainPhase]
    have eq : (substitute M B).step oracle last = (machine M (layout B)).step id last := by
      generalize last = u at label ⊢
      obtain ⟨l,r,t⟩ := u
      change l = some .finish at label
      subst l
      exact quiet _ _ _ rfl
    exact eq.trans (finish_step M _ id c stop)
  have ran := Segment.join copy (Segment.single stopStep)
  have cost : run.steps*(stepClock q).eval cap+1 ≤ (clock M inputSize p q).eval n := by
    simp only [clock,eval_add,eval_mul,eval_comp,eval_C,← size,cap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ run.steps_le_m) _
  refine ⟨finish M (layout B) c, ?_, rfl, ?_⟩
  · change Segment _ (initList (machine M (layout B)).toFinTM2 input) _ _
    rw [← start]
    exact Segment.extend ran cost
  · have tapes : (finish M (layout B) c).stk (.inl M.base.k₁) = c.stk M.base.k₁ :=
      StackPhaseLink.place_here (mainPhase M _) main_inj (fun _ => []) c.stk M.base.k₁
    change ((finish M (layout B) c).stk (.inl M.base.k₁)).map M.outputAlphabet = out
    rw [tapes]
    exact output

end NPOracle.BitQuerySubstitution
