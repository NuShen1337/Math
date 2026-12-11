import Theoretical.Machines.Core.StackDisjunctionTMModel

namespace NPOracle.StackDisjunctionTM

open Turing StateTransition

private theorem left_inj (A B : FinTM2) : Function.Injective (left A B).slot := fun _ _ => Sum.inl.inj
private theorem right_inj (A B : FinTM2) : Function.Injective (right A B).slot :=
  fun _ _ e => Sum.inl.inj (Sum.inr.inj e)

private theorem left_bank (A B : FinTM2) (a a' : A.Cfg) (b : B.Cfg) :
    StackPhaseLink.place (left A B) (bank A B a b) a'.stk = bank A B a' b := by
  apply StackPhaseLink.place_agrees _ (left_inj A B)
  · intro k; rfl
  · rintro (k | (k | u)) h
    · exact False.elim (h ⟨k, rfl⟩)
    · rfl
    · rfl

private theorem right_bank (A B : FinTM2) (a : A.Cfg) (b b' : B.Cfg) :
    StackPhaseLink.place (right A B) (bank A B a b) b'.stk = bank A B a b' := by
  apply StackPhaseLink.place_agrees _ (right_inj A B)
  · intro k; rfl
  · rintro (k | (k | u)) h
    · rfl
    · exact False.elim (h ⟨k, rfl⟩)
    · rfl

private abbrev RunsIn (M : FinTM2) (a b : M.Cfg) (n : Nat) :=
  Nonempty (EvalsToInTime M.step a (some b) n)

private theorem one (M : FinTM2) {a b : M.Cfg} (h : M.step a = some b) : RunsIn M a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (M : FinTM2) {a b c : M.Cfg} {m n : Nat} (h : RunsIn M a b m) (g : RunsIn M b c n) :
    RunsIn M a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨second⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans M.step m n a b (some c) first second⟩

def Computes (A : FinTM2) (ha : A.Γ A.k₁ = Bool) (a : A.Cfg) (x : Bool) (m : Nat) : Prop :=
  ∃ u : A.Cfg, Nonempty (EvalsToInTime A.step a (some u) m) ∧ u.l = none ∧ u.stk A.k₁ = [cast ha.symm x]

/-- Compose two actual Boolean computations on disjoint stacks. The
controller switch and the final Boolean readout cost one step each. -/
theorem run_or (A B : FinTM2) (ha : A.Γ A.k₁ = Bool) (hb : B.Γ B.k₁ = Bool)
    (a : A.Cfg) (b : B.Cfg) (x y : Bool) (m n : Nat)
    (la : a.l = some A.main) (va : a.var = A.initialState)
    (lb : b.l = some B.main) (vb : b.var = B.initialState)
    (first : Computes A ha a x m) (second : Computes B hb b y n) :
    Computes (machine A B ha hb) rfl (start A B a b) (x || y) (m + n + 2) := by
  obtain ⟨u,runA,haltA,bitA⟩ := first
  obtain ⟨v,runB,haltB,bitB⟩ := second
  let M := machine A B ha hb
  let t := bank A B u v
  let done : Cfg A B := ⟨none,.inr (.inr false),Function.update t (answer A B) [x || y]⟩
  have runL := StackPhaseLink.embed_run (left A B) (left_inj A B) (fun _ => rfl)
    (bank A B a b) A.m (instructions A B ha hb) (fun _ => rfl) runA
  have runR := StackPhaseLink.embed_run (right A B) (right_inj A B) (fun _ => rfl)
    (bank A B u b) B.m (instructions A B ha hb) (fun _ => rfl) runB
  have initial : StackPhaseLink.image (left A B) (bank A B a b) a = start A B a b := by
    unfold StackPhaseLink.image
    rw [la, va, left_bank]
    rfl
  have enter : M.step (StackPhaseLink.image (left A B) (bank A B a b) u) =
      some (StackPhaseLink.image (right A B) (bank A B u b) b) := by
    unfold StackPhaseLink.image
    rw [haltA, lb, vb, left_bank, right_bank]
    rfl
  have finish : M.step (StackPhaseLink.image (right A B) (bank A B u b) v) = some done := by
    unfold StackPhaseLink.image
    rw [haltB, right_bank]
    change some (TM2.stepAux (instructions A B ha hb (.inr (.inr true))) (.inr (.inl v.var)) t) = _
    have xHere : t (.inl A.k₁) = [cast ha.symm x] := bitA
    have yHere : t (.inr (.inl B.k₁)) = [cast hb.symm y] := bitB
    simp only [instructions, TM2.stepAux, xHere, yHere, List.head?_cons, Option.map_some, cast_cast]
    rfl
  rw [initial] at runL
  have joined := follow M (follow M (follow M runL (one M enter)) runR) (one M finish)
  rw [show m + 1 + n + 1 = m + n + 2 by omega] at joined
  refine ⟨done, joined, rfl, ?_⟩
  change Function.update t (answer A B) [x || y] (answer A B) = [x || y]
  rw [Function.update_self]

end NPOracle.StackDisjunctionTM
