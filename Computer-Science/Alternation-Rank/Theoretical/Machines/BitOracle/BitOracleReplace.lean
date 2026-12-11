import Theoretical.Machines.BitOracle.BitOracleReplaceBridge
import Theoretical.Machines.BitOracle.BitOracleReplaceTimeModel
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.BitOracleReplace

open Turing StateTransition

variable {M : Source} {Q : Query} {oracle : List Bool → List Bool}

private theorem query_step (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k))
    {a b : Q.Config} (h : Q.step oracle a = some b) :
    (machine M Q).step oracle (queryImage M Q l r t a) = some (queryImage M Q l r t b) := by
  let _ := Q.kDecidableEq
  obtain ⟨tag,reg,tapes⟩ := a
  cases tag with
  | none => cases h
  | some q =>
    let P := queryPhase M Q l r
    let frame := frozen M Q t
    let a : Q.Config := ⟨some q,reg,tapes⟩
    change (machine M Q).step oracle (StackPhaseLink.image P frame a) = some (StackPhaseLink.image P frame b)
    cases ask : Q.calls q with
    | false =>
      rw [ordinary (a := StackPhaseLink.image P frame a) (l := .query l r q) rfl ask]
      have step : Q.toFinTM2.step a = some b := by
        simpa only [a,BitValueOracleTime.Machine.step,ask,Bool.false_eq_true,↓reduceIte] using h
      exact StackPhaseLink.embed_step P (query_inj l r) (fun _ => rfl) frame Q.m _ (fun _ => rfl) step
    | true =>
      let v := (oracle ((tapes Q.queryStack).map Q.queryAlphabet)).map Q.replyAlphabet.symm
      let changed := Function.update tapes Q.replyStack v
      have step : (some (TM2.stepAux (Q.resume q) reg changed) : Option Q.Config) = some b := by
        simpa only [BitValueOracleTime.Machine.step,ask,↓reduceIte,changed,v] using h
      have read : StackPhaseLink.place P frame tapes (P.slot Q.queryStack) = tapes Q.queryStack :=
        StackPhaseLink.place_here P (query_inj l r) frame tapes Q.queryStack
      have placed : Function.update (StackPhaseLink.place P frame tapes) (P.slot Q.replyStack) v =
          StackPhaseLink.place P frame changed := StackPhaseLink.place_update P (query_inj l r) frame tapes Q.replyStack v
      change (if Q.calls q then some (TM2.stepAux (StackPhaseLink.code P (Q.resume q)) (P.save reg)
        (Function.update (StackPhaseLink.place P frame tapes) (P.slot Q.replyStack)
          ((oracle ((StackPhaseLink.place P frame tapes (P.slot Q.queryStack)).map Q.queryAlphabet)).map
            Q.replyAlphabet.symm))) else _) = _
      simp only [ask,↓reduceIte,read]
      have gate : Function.update (StackPhaseLink.place P frame tapes) (P.slot Q.replyStack)
          ((oracle ((tapes Q.queryStack).map Q.queryAlphabet)).map Q.replyAlphabet.symm) =
          StackPhaseLink.place P frame changed := placed
      rw [gate,StackPhaseLink.code_aux P (query_inj l r) (fun _ => rfl),Option.some.inj step]

theorem pop_answer (l : M.base.Λ) (r : M.base.σ) (t : ∀ k, List (M.base.Γ k)) (bit : Bool) :
    (machine M Q).step oracle (queryImage M Q l r t (haltList Q.toFinTM2 [Q.outputAlphabet.symm bit])) =
      some (mainImage M Q (TM2.stepAux (M.resume l bit) r t)) := by
  let _ := Q.kDecidableEq
  let _ := M.base.kDecidableEq
  let P := queryPhase M Q l r
  let frame := frozen M Q t
  let old := (haltList Q.toFinTM2 [Q.outputAlphabet.symm bit]).stk
  have value : StackPhaseLink.place P frame old (P.slot Q.k₁) = [Q.outputAlphabet.symm bit] :=
    (StackPhaseLink.place_here P (query_inj l r) frame old Q.k₁).trans (BitMachineCompose.halt_at Q.toFinTM2 _)
  have cleared : Function.update old Q.k₁ [] = (fun _ => []) := by
    funext k
    by_cases eq : k = Q.k₁
    · subst k
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne eq]
      exact BitMachineCompose.halt_else Q.toFinTM2 _ eq
  have blank : StackPhaseLink.place P frame (fun _ => []) = StackPhaseLink.place (mainPhase M Q) (fun _ => []) t := by
    rw [main_place]
    apply StackPhaseLink.place_agrees _ (query_inj l r) <;> intros <;> rfl
  have erase : Function.update (StackPhaseLink.place P frame old) (P.slot Q.k₁) [] =
      StackPhaseLink.place (mainPhase M Q) (fun _ => []) t := by
    have transport := StackPhaseLink.place_update P (query_inj l r) frame old Q.k₁ []
    rw [cleared,blank] at transport
    exact transport
  rw [ordinary (a := queryImage M Q l r t (haltList Q.toFinTM2 [Q.outputAlphabet.symm bit]))
    (l := .answer l r) rfl rfl]
  change some (TM2.stepAux (instructions M Q (.answer l r)) (.inr (.inl Q.initialState))
    (StackPhaseLink.place P frame old)) = _
  have output : StackPhaseLink.place P frame old (.inr (some Q.k₁)) = [Q.outputAlphabet.symm bit] := value
  have gone : Function.update (StackPhaseLink.place P frame old) (.inr (some Q.k₁)) [] =
    StackPhaseLink.place (mainPhase M Q) (fun _ => []) t := erase
  simp only [instructions,TM2.stepAux,output,List.head?_cons,List.tail_cons,Option.map_some,
    BitMachineCompose.digit,Sum.elim_inr,Equiv.apply_symm_apply,id_eq,Option.getD_some,gone]
  cases bit <;> exact congrArg some (StackPhaseLink.code_aux (mainPhase M Q) main_inj (fun _ => rfl) (fun _ => []) _ r t)

theorem plain_step (language : List Bool → Prop) (l : M.base.Λ) (r : M.base.σ)
    (t : ∀ k, List (M.base.Γ k)) {b : M.base.Cfg} (plain : M.calls l = false)
    (h : M.step (BitOracleTime.characteristic language) ⟨some l,r,t⟩ = some b) :
    (machine M Q).step oracle (mainImage M Q ⟨some l,r,t⟩) = some (mainImage M Q b) := by
  let _ := M.base.kDecidableEq
  change (if M.calls l then _ else (some (TM2.stepAux (M.base.m l) r t) : Option M.base.Cfg)) = some b at h
  simp only [plain,Bool.false_eq_true,↓reduceIte] at h
  rw [ordinary (a := mainImage M Q ⟨some l,r,t⟩) (l := .main l) rfl rfl]
  change some (TM2.stepAux (instructions M Q (.main l)) (.inl r)
    (StackPhaseLink.place (mainPhase M Q) (fun _ => []) t)) = _
  simp only [instructions,plain,Bool.false_eq_true,↓reduceIte]
  exact congrArg some ((StackPhaseLink.code_aux (mainPhase M Q) main_inj (fun _ => rfl) (fun _ => [])
    (M.base.m l) r t).trans (congrArg (mainImage M Q) (Option.some.inj h)))

/-- Every original transition is replayed from a clean subroutine bank.
An oracle transition includes the original query snapshot, a real
subroutine run, and the original continuation with the recovered bit. -/
theorem simulate_step {language : List Bool → Prop} {time : Polynomial Nat}
    (compute : QueryComputes Q oracle language time) {a b : M.base.Cfg}
    (h : M.step (BitOracleTime.characteristic language) a = some b) :
    Runs M Q oracle (mainImage M Q a) (mainImage M Q b)
      ((stepClock time).eval (a.stk M.queryStack).length) := by
  obtain ⟨tag,r,t⟩ := a
  cases tag with
  | none => cases h
  | some l =>
    cases ask : M.calls l with
    | false =>
      exact widen (one (plain_step language l r t ask h))
        (by simp only [stepClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]; omega)
    | true =>
      let _ := M.base.kDecidableEq
      let raw := (t M.queryStack).map M.queryAlphabet
      let bit := BitOracleTime.characteristic language raw
      have next : (some (TM2.stepAux (M.resume l bit) r t) : Option M.base.Cfg) = some b := by
        simpa only [BitOracleTime.Machine.step,ask,↓reduceIte,raw,bit] using h
      have copy := snapshot (oracle := oracle) M Q l r t ask
      have run := map_timed_run (queryImage M Q l r t) (fun _ _ => query_step l r t) (compute raw)
      have pop := one (oracle := oracle) (pop_answer (Q := Q) l r t bit)
      have seq := follow (follow copy run) pop
      rw [Option.some.inj next] at seq
      have cost : 1+2*((t M.queryStack).length+1)+time.eval raw.length+1 =
          (stepClock time).eval (t M.queryStack).length := by
        dsimp only [stepClock,raw]
        simp only [List.length_map,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
        omega
      exact cost ▸ seq

end NPOracle.BitOracleReplace
