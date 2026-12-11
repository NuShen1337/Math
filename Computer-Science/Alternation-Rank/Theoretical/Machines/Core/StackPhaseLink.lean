import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.StackPhaseLink

open Turing StateTransition

variable {K J Λ L σ τ : Type} {Γ : K → Type} {Δ : J → Type}

/-- The machine part owns the stacks in the image of its stack map. Its
registers are embedded in the controller's finite register type. -/
structure Phase (Γ : K → Type) (Λ σ : Type) (Δ : J → Type) (L τ : Type) where
  slot : K → J
  alphabet : ∀ k, Γ k = Δ (slot k)
  load : τ → σ
  save : σ → τ
  label : Λ → L
  stop : L

variable (p : Phase Γ Λ σ Δ L τ)

def code : TM2.Stmt Γ Λ σ → TM2.Stmt Δ L τ
  | .push k f q => .push (p.slot k) (fun t => cast (p.alphabet k) (f (p.load t))) (code q)
  | .peek k f q => .peek (p.slot k)
      (fun t x => p.save (f (p.load t) (x.map (cast (p.alphabet k).symm)))) (code q)
  | .pop k f q => .pop (p.slot k)
      (fun t x => p.save (f (p.load t) (x.map (cast (p.alphabet k).symm)))) (code q)
  | .load f q => .load (fun t => p.save (f (p.load t))) (code q)
  | .branch f q r => .branch (fun t => f (p.load t)) (code q) (code r)
  | .goto f => .goto (fun t => p.label (f (p.load t)))
  | .halt => .goto (fun _ => p.stop)

def encodeTape (k : K) (word : List (Γ k)) : List (Δ (p.slot k)) :=
  cast (congrArg List (p.alphabet k)) word

noncomputable def place (frame : ∀ j, List (Δ j)) (word : ∀ k, List (Γ k)) :
    ∀ j, List (Δ j) := by
  classical
  exact fun j => if h : ∃ k, p.slot k = j then h.choose_spec ▸ encodeTape p h.choose (word h.choose) else frame j

theorem place_here (inj : Function.Injective p.slot) (frame : ∀ j, List (Δ j))
    (word : ∀ k, List (Γ k)) (k : K) : place p frame word (p.slot k) = encodeTape p k (word k) := by
  let h : ∃ j, p.slot j = p.slot k := ⟨k, rfl⟩
  unfold place
  rw [dite_eq_left h]
  have eq (j : K) (e : p.slot j = p.slot k) : (e ▸ encodeTape p j (word j) : List (Δ (p.slot k))) =
      encodeTape p k (word k) := by
    obtain rfl := inj e
    rfl
  exact eq _ _

theorem place_other (frame : ∀ j, List (Δ j)) (word : ∀ k, List (Γ k)) (s : J)
    (h : ¬∃ k, p.slot k = s) : place p frame word s = frame s := by simp only [place, dite_eq_right h]

theorem place_agrees (inj : Function.Injective p.slot) (frame dest : ∀ j, List (Δ j)) (word : ∀ k, List (Γ k))
    (inside : ∀ k, dest (p.slot k) = encodeTape p k (word k))
    (outside : ∀ j, (¬∃ k, p.slot k = j) → dest j = frame j) : place p frame word = dest := by
  funext s
  by_cases hit : ∃ k, p.slot k = s
  · obtain ⟨j, rfl⟩ := hit
    exact (place_here p inj frame word j).trans (inside j).symm
  · exact (place_other p _ _ _ hit).trans (outside s hit).symm

noncomputable def image (frame : ∀ j, List (Δ j)) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Δ L τ :=
  ⟨some (c.l.elim p.stop p.label), p.save c.var, place p frame c.stk⟩

variable [DecidableEq K] [DecidableEq J]

theorem place_update (inj : Function.Injective p.slot) (frame : ∀ j, List (Δ j))
    (t : ∀ k, List (Γ k)) (k : K) (w : List (Γ k)) :
    Function.update (place p frame t) (p.slot k) (encodeTape p k w) = place p frame (Function.update t k w) := by
  funext s
  by_cases hit : ∃ j, p.slot j = s
  · obtain ⟨j, rfl⟩ := hit
    by_cases e : j = k
    · subst j
      simp only [Function.update_self, place_here p inj]
    · rw [Function.update_of_ne (fun h => e (inj h)), place_here p inj, place_here p inj, Function.update_of_ne e]
  · rw [Function.update_of_ne (fun h => hit ⟨k, h.symm⟩), place_other p _ _ _ hit, place_other p _ _ _ hit]

private theorem head_encode {A B : Type} (e : A = B) (t : List A) :
    (cast (congrArg List e) t).head?.map (cast e.symm) = t.head? := by cases e; cases t <;> rfl

private theorem tail_encode {A B : Type} (e : A = B) (t : List A) :
    (cast (congrArg List e) t).tail = cast (congrArg List e) t.tail := by cases e; rfl

private theorem cons_encode {A B : Type} (e : A = B) (a : A) (t : List A) :
    cast e a :: cast (congrArg List e) t = cast (congrArg List e) (a :: t) := by cases e; rfl

theorem code_aux (inj : Function.Injective p.slot) (reg : ∀ x, p.load (p.save x) = x)
    (frame : ∀ j, List (Δ j)) (q : TM2.Stmt Γ Λ σ) (r : σ) (t : ∀ k, List (Γ k)) :
    TM2.stepAux (code p q) (p.save r) (place p frame t) = image p frame (TM2.stepAux q r t) := by
  induction q generalizing r t with
  | push k f q ih =>
    simp only [code, TM2.stepAux, reg, place_here p inj, encodeTape, cons_encode]
    change TM2.stepAux (code p q) (p.save r)
      (Function.update (place p frame t) (p.slot k) (encodeTape p k (f r :: t k))) = _
    rw [place_update p inj]
    exact ih _ _
  | peek k f q ih =>
    simp only [code, TM2.stepAux, reg, place_here p inj, encodeTape]
    rw [head_encode (p.alphabet k) (t k)]
    exact ih _ _
  | pop k f q ih =>
    simp only [code, TM2.stepAux, reg, place_here p inj, encodeTape]
    rw [head_encode (p.alphabet k) (t k), tail_encode (p.alphabet k) (t k)]
    change TM2.stepAux (code p q) (p.save (f r (t k).head?))
      (Function.update (place p frame t) (p.slot k) (encodeTape p k (t k).tail)) = _
    rw [place_update p inj]
    exact ih _ _
  | load f q ih => simpa only [code, TM2.stepAux, reg] using ih (f r) t
  | branch f yes no hy hn => cases h : f r <;> simp [code, TM2.stepAux, reg, h, hy, hn]
  | goto f => simp [code, TM2.stepAux, image, reg]
  | halt => rfl

theorem embed_step (inj : Function.Injective p.slot) (reg : ∀ x, p.load (p.save x) = x)
    (frame : ∀ j, List (Δ j)) (src : Λ → TM2.Stmt Γ Λ σ) (dst : L → TM2.Stmt Δ L τ)
    (ins : ∀ l, dst (p.label l) = code p (src l)) {a b : TM2.Cfg Γ Λ σ}
    (h : TM2.step src a = some b) : TM2.step dst (image p frame a) = some (image p frame b) := by
  obtain ⟨l, r, t⟩ := a
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (src l) r t) = some b at h
    cases h
    change some (TM2.stepAux (dst (p.label l)) (p.save r) (place p frame t)) = _
    rw [ins l, code_aux p inj reg]

private theorem iterate_some {A B : Type} (f : A → Option A) (g : B → Option B) (φ : A → B)
    (lift : ∀ {x y}, f x = some y → g (φ x) = some (φ y)) (n : Nat) {a b : A}
    (h : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (φ a)) = some (φ b) := by
  induction n generalizing a with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    exact congrArg φ h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f a) = some b at h
    change (flip bind g)^[n] (g (φ a)) = some (φ b)
    cases hf : f a with
    | none =>
      have empty : (flip bind f)^[n] (none : Option A) = none :=
        Function.iterate_fixed (f := flip bind f) (x := (none : Option A)) rfl n
      rw [hf, empty] at h
      cases h
    | some z => rw [lift hf]; exact ih (by simpa only [hf] using h)

theorem embed_run (inj : Function.Injective p.slot) (reg : ∀ x, p.load (p.save x) = x)
    (frame : ∀ j, List (Δ j)) (src : Λ → TM2.Stmt Γ Λ σ) (dst : L → TM2.Stmt Δ L τ)
    (ins : ∀ l, dst (p.label l) = code p (src l)) {a b : TM2.Cfg Γ Λ σ} {n : Nat}
    (h : Nonempty (EvalsToInTime (TM2.step src) a (some b) n)) :
    Nonempty (EvalsToInTime (TM2.step dst) (image p frame a) (some (image p frame b)) n) := by
  obtain ⟨run⟩ := h
  exact ⟨⟨⟨run.steps, iterate_some _ _ _ (embed_step p inj reg frame src dst ins)
    run.steps run.evals_in_steps⟩, run.steps_le_m⟩⟩

end NPOracle.StackPhaseLink
