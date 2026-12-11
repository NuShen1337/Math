import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.StackBlockLink

open Turing StateTransition

variable {K J Λ L σ : Type} {Γ : K → Type} {Δ : J → Type}

/-- A controller's stacks and the stacks of a callable finite machine. -/
abbrev Alphabet (Δ : J → Type) (Γ : K → Type) : J ⊕ K → Type
  | .inl j => Δ j
  | .inr k => Γ k

def stores (controller : (j : J) → List (Δ j)) (callee : (k : K) → List (Γ k)) :
    (s : J ⊕ K) → List (Alphabet Δ Γ s)
  | .inl j => controller j
  | .inr k => callee k

/-- Redirect the callee's halt to the controller's continuation. -/
def code (label : Λ → L) (resume : L) : TM2.Stmt Γ Λ σ → TM2.Stmt (Alphabet Δ Γ) L σ
  | .push k f q => .push (.inr k) f (code label resume q)
  | .peek k f q => .peek (.inr k) f (code label resume q)
  | .pop k f q => .pop (.inr k) f (code label resume q)
  | .load f q => .load f (code label resume q)
  | .branch f q r => .branch f (code label resume q) (code label resume r)
  | .goto f => .goto (label ∘ f)
  | .halt => .goto (fun _ => resume)

def image (label : Λ → L) (resume : L) (frame : (j : J) → List (Δ j))
    (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (Alphabet Δ Γ) L σ :=
  ⟨some (c.l.elim resume label), c.var, stores frame c.stk⟩

variable [DecidableEq K] [DecidableEq J]

private theorem update_callee (frame : ∀ j, List (Δ j)) (callee : ∀ k, List (Γ k))
    (k : K) (word : List (Γ k)) :
    Function.update (stores frame callee) (.inr k) word =
      stores frame (Function.update callee k word) := by
  funext s
  cases s with
  | inl j => rfl
  | inr i =>
    change Function.update (β := fun s : J ⊕ K => List (Alphabet Δ Γ s))
      (stores frame callee) (.inr k) word (.inr i) = Function.update callee k word i
    by_cases h : i = k
    · subst i
      exact (Function.update_self (β := fun s : J ⊕ K => List (Alphabet Δ Γ s))
        (.inr k) word _).trans (Function.update_self (β := fun u => List (Γ u)) k word callee).symm
    · have ne : (Sum.inr i : J ⊕ K) ≠ Sum.inr k := fun e => h (Sum.inr.inj e)
      exact (Function.update_of_ne (β := fun s : J ⊕ K => List (Alphabet Δ Γ s))
        ne word _).trans (Function.update_of_ne (β := fun u => List (Γ u)) h word callee).symm

private theorem code_step_aux (label : Λ → L) (resume : L) (frame : ∀ j, List (Δ j))
    (q : TM2.Stmt Γ Λ σ) (r : σ) (tape : ∀ k, List (Γ k)) :
    TM2.stepAux (code label resume q) r (stores frame tape) =
      image label resume frame (TM2.stepAux q r tape) := by
  induction q generalizing r tape with
  | push k f q ih =>
    simp only [code, TM2.stepAux, stores]
    rw [update_callee frame tape k (f r :: tape k)]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [code, TM2.stepAux, stores]
    rw [update_callee frame tape k (tape k).tail]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q no ihq ihr =>
    cases h : f r <;> simp [code, TM2.stepAux, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

theorem embed_step (label : Λ → L) (resume : L) (frame : ∀ j, List (Δ j))
    (src : Λ → TM2.Stmt Γ Λ σ) (dst : L → TM2.Stmt (Alphabet Δ Γ) L σ)
    (hcode : ∀ l, dst (label l) = code label resume (src l)) {a b : TM2.Cfg Γ Λ σ}
    (h : TM2.step src a = some b) :
    TM2.step dst (image label resume frame a) = some (image label resume frame b) := by
  rcases a with ⟨l, r, tape⟩
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (src l) r tape) = some b at h
    cases h
    change some (TM2.stepAux (dst (label l)) r (stores frame tape)) = _
    rw [hcode, code_step_aux]

private theorem iterate_some {A B : Type} (f : A → Option A) (g : B → Option B) (image : A → B)
    (lift : ∀ {x y}, f x = some y → g (image x) = some (image y)) (n : Nat) {a b : A}
    (h : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (image a)) = some (image b) := by
  induction n generalizing a with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    exact congrArg image h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f a) = some b at h
    change (flip bind g)^[n] (g (image a)) = some (image b)
    cases hf : f a with
    | none =>
      have empty : (flip bind f)^[n] (none : Option A) = none :=
        Function.iterate_fixed (f := flip bind f) (x := (none : Option A)) rfl n
      rw [hf, empty] at h
      cases h
    | some a' => rw [lift hf]; exact ih (by simpa only [hf] using h)

/-- Calling a machine inside the controller preserves the original step bound
and every controller stack. -/
theorem embed_run (label : Λ → L) (resume : L) (frame : ∀ j, List (Δ j))
    (src : Λ → TM2.Stmt Γ Λ σ) (dst : L → TM2.Stmt (Alphabet Δ Γ) L σ)
    (hcode : ∀ l, dst (label l) = code label resume (src l)) {a b : TM2.Cfg Γ Λ σ} {n : Nat}
    (h : Nonempty (EvalsToInTime (TM2.step src) a (some b) n)) :
    Nonempty (EvalsToInTime (TM2.step dst) (image label resume frame a)
      (some (image label resume frame b)) n) := by
  obtain ⟨run⟩ := h
  exact ⟨⟨⟨run.steps, iterate_some _ _ _ (embed_step label resume frame src dst hcode)
    run.steps run.evals_in_steps⟩, run.steps_le_m⟩⟩

end NPOracle.StackBlockLink
