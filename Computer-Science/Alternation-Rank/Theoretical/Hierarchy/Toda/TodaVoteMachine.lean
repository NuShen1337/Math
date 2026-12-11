import Theoretical.Hierarchy.Toda.TodaVoteRead
import Theoretical.Hierarchy.Toda.TodaSharpModel
import Theoretical.Machines.BitOracle.BitOracleTrace
import Theoretical.Hierarchy.Advice.CountDigitOutput

namespace NPOracle.TodaVote.Output

open Turing BitOracleTime TodaExistential.Timed.CountAccess

inductive Control where
  | call | reverse | skip
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.call,.reverse,.skip]
  (by intro i; cases i <;> simp)

variable (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool)

abbrev Stack := M.K ⊕ Bool
abbrev Alphabet : Stack M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool
abbrev Label := Control ⊕ M.Λ
abbrev Reg := M.σ × Option Bool × Bool
abbrev Tapes := ∀ k : Stack M, List (Alphabet M k)
abbrev Work := ∀ k, List (M.Γ k)
abbrev Code := TM2.Stmt (Alphabet M) (Label M) (Reg M)
abbrev Cfg := TM2.Cfg (Alphabet M) (Label M) (Reg M)

instance : DecidableEq (Stack M) :=
  letI := M.kDecidableEq
  inferInstanceAs (DecidableEq (M.K ⊕ Bool))

def phase : StackPhaseLink.Phase M.Γ M.Λ M.σ (Alphabet M) (Label M) (Reg M) where
  slot := .inl
  alphabet _ := rfl
  load := Prod.fst
  save v := (v,none,false)
  label := .inr
  stop := .inl .reverse

def go (c : Control) : Code M :=
  .load (fun r => (r.1,none,r.2.2)) (.goto fun _ => .inl c)

def control : Control → Code M
  | .call => .halt
  | .reverse => .pop (.inr false) (fun r b => (r.1,b,false))
      (.branch (fun r => r.2.1.isSome)
        (.push (.inr true) (fun r => r.2.1.getD false) (go M .reverse)) (go M .skip))
  | .skip => .pop (.inl M.k₁) (fun r b => (r.1,b.map (fun _ => true),r.2.2))
      (.branch (fun r => r.2.1.isSome)
        (.pop (.inr true) (fun r b => (r.1,none,b.getD false)) (go M .skip))
        (.peek (.inr true) (fun r b => (r.1,b,r.2.2))
          (.push (.inr false) (fun r => r.2.1.getD false || r.2.2) .halt)))

def calls : Label M → Bool
  | .inl .call => true
  | _ => false

/- The only query is the original input. While the reply is held
separately, M writes one marker per random bit. The final loop reads
the top two digits of the relevant residue. -/
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : BitValueOracleTime.Machine where
  K := Stack M
  Γ := Alphabet M
  Λ := Label M
  σ := Reg M
  k₀ := .inl M.k₀
  k₁ := .inr false
  main := .inl .call
  initialState := (M.initialState,none,false)
  Γk₀Fin := M.Γk₀Fin
  m := Sum.elim (control M) (fun l => StackPhaseLink.code (phase M) (M.m l))
  inputAlphabet := input
  outputAlphabet := Equiv.refl Bool
  queryStack := .inl M.k₀
  queryAlphabet := input
  replyStack := .inr false
  replyAlphabet := Equiv.refl Bool
  calls := calls M
  resume := fun _ => .goto fun _ => .inr M.main

def bank (w : Work M) (raw rev : List Bool) : Tapes M
  | .inl k => w k
  | .inr false => raw
  | .inr true => rev

def stage (c : Control) (v : M.σ) (t : Work M) (raw rev : List Bool) (prev : Bool) : Cfg M :=
  ⟨some (.inl c),(v,none,prev),bank M t raw rev⟩

variable (O : List Bool → List Bool)

abbrev Runs := TraceWithin ((machine M input).step O) (asked (machine M input))

theorem rawStack (t : Work M) (raw rev xs : List Bool) :
    Function.update (bank M t raw rev) (.inr false) xs = bank M t xs rev := by
  funext j
  rcases j with (j|(_|_)) <;> rfl

theorem revStack (t : Work M) (raw rev xs : List Bool) :
    Function.update (bank M t raw rev) (.inr true) xs = bank M t raw xs := by
  funext j
  rcases j with (j|(_|_)) <;> rfl

attribute [local instance] FinTM2.kDecidableEq

theorem work (t : Work M) (raw rev : List Bool) (k : M.K) (xs : List (M.Γ k)) :
    Function.update (bank M t raw rev) (.inl k) xs =
      bank M (Function.update t k xs) raw rev := by
  funext j
  cases j with
  | inl j =>
    by_cases e : j = k
    · subst j; simp [bank]
    · simp [Function.update,e,bank]
  | inr j => cases j <;> rfl

theorem run_one (c : Control) (v : M.σ) (t : Work M) (raw rev : List Bool) (prev : Bool)
    {d : Cfg M} (quiet : calls M (.inl c) = false)
    (eq : TM2.stepAux (control M c) (v,none,prev) (bank M t raw rev) = d) :
    Runs M input O (stage M c v t raw rev prev) d 1 [] := by
  have step : (machine M input).step O (stage M c v t raw rev prev) = some d := by
    change (if calls M (.inl c) then _ else some (TM2.stepAux (control M c)
      (v,none,prev) (bank M t raw rev))) = _
    simp only [quiet,Bool.false_eq_true,↓reduceIte,eq]
  have h := trace_single (ask := asked (machine M input)) step
  have e : asked (machine M input) (stage M c v t raw rev prev) = none := by
    change (if calls M (.inl c) then _ else none) = _
    simp [quiet]
  rw [e] at h
  exact h

end NPOracle.TodaVote.Output
