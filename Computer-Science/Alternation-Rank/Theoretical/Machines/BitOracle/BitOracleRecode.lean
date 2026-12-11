import Theoretical.Machines.BitOracle.BitOracleSequenceModel
import Theoretical.Machines.BitOracle.BitOraclePrecompose
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.BitOracleSequence

open Turing StateTransition BitOracleTime BitMachineCompose

section Recode

variable {K Λ σ : Type} {Γ Δ : K → Type} (e : ∀ k, Γ k ≃ Δ k) [DecidableEq K]

private theorem map_update (t : (k : K) → List (Γ k)) (k : K) (s : List (Γ k)) :
    Function.update (fun i => (t i).map (e i)) k (s.map (e k)) =
      (fun i => (Function.update t k s i).map (e i)) := by
  funext i
  by_cases h : i = k
  · subst i
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]

omit [DecidableEq K] in
private theorem head (k : K) (s : List (Γ k)) :
    (s.map (e k)).head?.map (e k).symm = s.head? := by cases s <;> simp

theorem recode_aux (q : TM2.Stmt Γ Λ σ) (r : σ) (t : (k : K) → List (Γ k)) :
    TM2.stepAux (recode e q) r (fun k => (t k).map (e k)) = recorded e (TM2.stepAux q r t) := by
  induction q generalizing r t with
  | push k f q ih =>
    simp only [recode,TM2.stepAux,← List.map_cons,map_update]
    exact ih _ _
  | peek k f q ih =>
    simp only [recode,TM2.stepAux,head]
    exact ih _ _
  | pop k f q ih =>
    simp only [recode,TM2.stepAux,head,← List.map_tail,map_update]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q u ih jh =>
    simp only [recode,TM2.stepAux]
    cases f r
    · exact jh _ _
    · exact ih _ _
  | goto | halt => rfl

end Recode

variable (A B : Machine)

theorem injective : Function.Injective (phase A B).slot := by
  intro i j
  change slot A B i = slot A B j → _
  unfold slot port
  split <;> split <;> simp_all

noncomputable def image (c : A.base.Cfg) : Cfg A.base B.base :=
  StackPhaseLink.image (phase A B) (fun _ => []) (recorded (encode A B) c)

private theorem query_values (c : A.base.Cfg) :
    ((image A B c).stk (.inr (some B.queryStack))).map B.queryAlphabet =
      (c.stk A.queryStack).map A.queryAlphabet := by
  have h := StackPhaseLink.place_here (phase A B) (injective A B)
    (fun _ => []) (recorded (encode A B) c).stk A.queryStack
  change (image A B c).stk (slot A B A.queryStack) =
    (c.stk A.queryStack).map (encode A B A.queryStack) at h
  let reads (p : Σ j : Slot A.base B.base, A.base.Γ A.queryStack ≃ Alphabet A.base B.base j) :=
    (image A B c).stk p.1 = (c.stk A.queryStack).map p.2
  have good : reads (port A B A.queryStack) := h
  have ep : port A B A.queryStack =
      ⟨.inr (some B.queryStack), A.queryAlphabet.trans B.queryAlphabet.symm⟩ := by
    unfold port
    rw [dite_eq_left rfl]
    rfl
  rw [ep] at good
  change (image A B c).stk (.inr (some B.queryStack)) =
    (c.stk A.queryStack).map (A.queryAlphabet.trans B.queryAlphabet.symm) at good
  rw [good]
  simp [List.map_map,Function.comp_def]

theorem first_step (O : List Bool → Bool) (a b : A.base.Cfg) (h : A.step O a = some b) :
    (sequence A B).step O (image A B a) = some (image A B b) := by
  let _ := A.base.kDecidableEq
  obtain ⟨tag,r,w⟩ := a
  cases tag with
  | none => cases h
  | some l =>
    let c : A.base.Cfg := ⟨some l,r,w⟩
    let reply := O ((w A.queryStack).map A.queryAlphabet)
    let q := if A.calls l then A.resume l reply else A.base.m l
    have eq : TM2.stepAux q r w = b := by
      cases v : A.calls l <;> simp [q,reply,Machine.step,FinTM2.step,TM2.step,v] at h ⊢ <;>
        exact Option.some.inj h
    have sim := StackPhaseLink.code_aux (phase A B) (injective A B) (fun _ => rfl)
      (fun _ => []) (recode (encode A B) q) r (fun k => (w k).map (encode A B k))
    rw [recode_aux,eq] at sim
    change (if A.calls l then some (TM2.stepAux (StackPhaseLink.code (phase A B)
      (recode (encode A B) (A.resume l (O (((image A B c).stk (.inr (some B.queryStack))).map B.queryAlphabet)))))
      (image A B c).var (image A B c).stk)
      else some (TM2.stepAux (StackPhaseLink.code (phase A B) (recode (encode A B) (A.base.m l)))
        (image A B c).var (image A B c).stk)) = _
    rw [query_values]
    cases v : A.calls l <;> simp only [q,v,Bool.false_eq_true,↓reduceIte] at sim ⊢ <;>
      exact congrArg some sim

end NPOracle.BitOracleSequence
