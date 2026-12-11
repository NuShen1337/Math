import Theoretical.Rank.RankCoNP

namespace NPOracle.NondeterministicTime.Segment

open Turing StateTransition

variable (M : Machine)

def Reach (a b : M.Config) (bound : Nat) :=
  ∃ n ≤ bound, Run M.step a n b

def Stops (a : M.Config) :=
  ∃ d n, Run M.step a n d ∧ d.l = none ∧ M.accept d.var = true

/-- A deterministic part of a branching computation. Soundness holds
for every continuation, with no restriction on its remaining length. -/
structure Forced (a b : M.Config) (bound : Nat) : Prop where
  reach : Reach M a b bound
  sound : Stops M a → Stops M b

variable {M} {a b c : M.Config} {p q : Nat}

theorem Reach.then_run (h : Reach M a b p) (g : Reach M b c q) : Reach M a c (p+q) := by
  obtain ⟨i,hi,t⟩ := h
  obtain ⟨j,hj,u⟩ := g
  refine ⟨i+j,Nat.add_le_add hi hj,?_⟩
  clear hi hj
  induction t with
  | refl => simpa using u
  | step choice step _ ih =>
    rw [Nat.succ_add]
    exact .step choice step (ih u)

theorem Reach.one (bit : M.Choice) (h : M.step bit a = some b) : Reach M a b 1 :=
  ⟨1,le_rfl,.step bit h (.refl _)⟩

theorem advance {f : M.Choice → M.Config} (move : ∀ i, M.step i a = some (f i))
    (live : a.l ≠ none) (h : Stops M a) : ∃ i, Stops M (f i) := by
  obtain ⟨d,n,run,halt,out⟩ := h
  cases run with
  | refl => exact False.elim (live halt)
  | step i step tail =>
    rw [move] at step
    obtain rfl := Option.some.inj step
    exact ⟨i,_,_,tail,halt,out⟩

theorem stuck (i : M.Choice) (h : a.l = none) : M.step i a = none := by
  obtain ⟨tag,v,t⟩ := a
  cases tag with
  | none => rfl
  | some _ => cases h

theorem Forced.one (bit : M.Choice) (move : ∀ i, M.step i a = some b) :
    Forced M a b 1 := by
  refine ⟨Reach.one bit (move bit),fun h => ?_⟩
  have live : a.l ≠ none := by
    intro e
    have eq := stuck bit e
    rw [move] at eq
    cases eq
  exact (advance (f := fun _ => b) move live h).elim (fun _ s => s)

theorem Forced.join (h : Forced M a b p) (g : Forced M b c q) : Forced M a c (p+q) :=
  ⟨h.reach.then_run g.reach,g.sound ∘ h.sound⟩

theorem Forced.widen (h : Forced M a b p) (le : p ≤ q) : Forced M a b q :=
  ⟨by obtain ⟨i,hi,r⟩ := h.reach; exact ⟨i,hi.trans le,r⟩,h.sound⟩

theorem Forced.map {X : Type} {δ : X → Option X} (bit : M.Choice) (im : X → M.Config)
    (step : ∀ x y, δ x = some y → ∀ i, M.step i (im x) = some (im y))
    {x y : X} (h : Nonempty (EvalsToInTime δ x (some y) p)) :
    Forced M (im x) (im y) p := by
  obtain ⟨r⟩ := h
  have loop {u v : X} {n : Nat} (t : Run (fun _ : Unit => δ) u n v) :
      Forced M (im u) (im v) n := by
    induction t with
    | refl => exact ⟨⟨0,le_rfl,.refl _⟩,id⟩
    | step _ edge _ ih =>
      rw [Nat.add_comm]
      exact (Forced.one bit (step _ _ edge)).join ih
  exact (loop (SATGeneratedDecisionTM.trace_of_iterated δ r.steps r.evals_in_steps)).widen r.steps_le_m

theorem final {d : M.Config} (halt : d.l = none) (h : Stops M d) : M.accept d.var = true := by
  obtain ⟨z,n,r,_,out⟩ := h
  cases r with
  | refl => exact out
  | step i edge _ =>
    rw [stuck i halt] at edge
    cases edge

end NPOracle.NondeterministicTime.Segment
