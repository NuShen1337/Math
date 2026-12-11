import Theoretical.Machines.BitOracle.BitMachineComposeModel

namespace NPOracle.BitMachineCompose

open Turing StateTransition

variable {A B : FinTM2} {out : A.Γ A.k₁ ≃ Bool} {inp : B.Γ B.k₀ ≃ Bool}

abbrev RunsIn (out : A.Γ A.k₁ ≃ Bool) (inp : B.Γ B.k₀ ≃ Bool) (x y : Cfg A B) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine A B out inp).step x (some y) n)

theorem one {x y : Cfg A B} (h : (machine A B out inp).step x = some y) : RunsIn out inp x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow {x y z : Cfg A B} {p q : Nat} (a : RunsIn out inp x y p) (b : RunsIn out inp y z q) :
    RunsIn out inp x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine A B out inp).step p q _ _ _ a b⟩

theorem init_at (M : FinTM2) (ls : List (M.Γ M.k₀)) : (initList M ls).stk M.k₀ = ls := by simp [initList]
theorem init_else (M : FinTM2) (ls : List (M.Γ M.k₀)) {k : M.K} (h : k ≠ M.k₀) :
    (initList M ls).stk k = [] := by simp [initList, h]
theorem halt_at (M : FinTM2) (ls : List (M.Γ M.k₁)) : (haltList M ls).stk M.k₁ = ls := by simp [haltList]
theorem halt_else (M : FinTM2) (ls : List (M.Γ M.k₁)) {k : M.K} (h : k ≠ M.k₁) :
    (haltList M ls).stk k = [] := by simp [haltList, h]

@[simp] theorem init_empty (M : FinTM2) (k : M.K) : (initList M []).stk k = [] := by
  by_cases h : k = M.k₀
  · subst k; exact init_at M []
  · exact init_else M [] h

@[simp] theorem halt_empty (M : FinTM2) (k : M.K) : (haltList M []).stk k = [] := by
  by_cases h : k = M.k₁
  · subst k; exact halt_at M []
  · exact halt_else M [] h

private theorem save_tape (src new : List (A.Γ A.k₁)) (scratch : List Bool) (dst : List (B.Γ B.k₀)) :
    Function.update (tapes A B src scratch dst) (.inl A.k₁) new = tapes A B new scratch dst := by
  funext k
  rcases k with (a | b)
  · by_cases h : a = A.k₁
    · subst a; simp [tapes, halt_at]
    · rw [Function.update_of_ne (fun e => h (Sum.inl.inj e))]
      simp [tapes, halt_else _ _ h]
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    cases b <;> rfl

private theorem scratch_tape (src : List (A.Γ A.k₁)) (scratch new : List Bool) (dst : List (B.Γ B.k₀)) :
    Function.update (tapes A B src scratch dst) (.inr none) new = tapes A B src new dst := by
  funext k
  rcases k with (a | (_ | b))
  · exact Function.update_of_ne (β := fun k => List (Alphabet A B k)) (a' := .inr none) Sum.inl_ne_inr new _
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (β := fun k => List (Alphabet A B k))
      (fun e => Option.some_ne_none _ (Sum.inr.inj e)) new _

private theorem restore_tape (src : List (A.Γ A.k₁)) (scratch : List Bool) (dst new : List (B.Γ B.k₀)) :
    Function.update (tapes A B src scratch dst) (.inr (some B.k₀)) new = tapes A B src scratch new := by
  funext k
  rcases k with (a | (_ | b))
  · exact Function.update_of_ne (β := fun k => List (Alphabet A B k)) (a' := .inr (some B.k₀)) Sum.inl_ne_inr new _
  · exact Function.update_of_ne (β := fun k => List (Alphabet A B k))
      (a' := .inr (some B.k₀)) (fun e => Option.some_ne_none _ (Sum.inr.inj e).symm) new _
  · by_cases h : b = B.k₀
    · subst b; simp [tapes, init_at]
    · rw [Function.update_of_ne (fun e => h (Option.some.inj (Sum.inr.inj e)))]
      simp [tapes, init_else _ _ h]

theorem second_start (dst : List (B.Γ B.k₀)) :
    StackPhaseLink.image (secondPhase A B) (fun _ => []) (initList B dst) =
      ⟨some (.second B.main), .inr (.inl B.initialState), tapes A B [] [] dst⟩ := by
  refine congrArg (TM2.Cfg.mk (some (.second B.main : Label A.Λ B.Λ))
    (.inr (.inl B.initialState) : Register A B)) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ h => Option.some.inj (Sum.inr.inj h))
  · intro k; rfl
  · intro k other
    rcases k with (a | (_ | b))
    · exact halt_empty A a
    · rfl
    · exact False.elim (other ⟨b, rfl⟩)

theorem save_step (b : A.Γ A.k₁) (src : List (A.Γ A.k₁)) (scratch : List Bool) :
    (machine A B out inp).step (bridge A B .save (b :: src) scratch []) =
      some (bridge A B .save src (out b :: scratch) []) := by
  change some (TM2.stepAux (instructions A B out inp .save) _ (tapes A B (b :: src) scratch [])) = _
  simp only [instructions, TM2.stepAux, tapes, halt_at, List.head?_cons, List.tail_cons, Option.map_some,
    digit, Sum.elim_inr, id_eq, Option.isSome_some, Option.getD_some, Bool.cond_true, jump]
  change some (TM2.Cfg.mk (some (Label.save : Label A.Λ B.Λ)) (.inr (.inr none) : Register A B)
    (Function.update (Function.update (tapes A B (b :: src) scratch []) (.inl A.k₁) src)
      (.inr none) (out b :: scratch))) = _
  rw [save_tape, scratch_tape]
  rfl

theorem save_last (scratch : List Bool) :
    (machine A B out inp).step (bridge A B .save [] scratch []) = some (bridge A B .restore [] scratch []) := by
  change some (TM2.stepAux (instructions A B out inp .save) _ (tapes A B [] scratch [])) = _
  simp only [instructions, TM2.stepAux, tapes, halt_at, List.head?_nil, List.tail_nil, Option.map_none,
    digit, Sum.elim_inr, id_eq, Option.isSome_none, Bool.cond_false, jump]
  change some (TM2.Cfg.mk (some (Label.restore : Label A.Λ B.Λ)) (.inr (.inr none) : Register A B)
    (Function.update (tapes A B [] scratch []) (.inl A.k₁) [])) = _
  rw [save_tape]
  rfl

theorem restore_step (b : Bool) (src : List Bool) (dst : List (B.Γ B.k₀)) :
    (machine A B out inp).step (bridge A B .restore [] (b :: src) dst) =
      some (bridge A B .restore [] src (inp.symm b :: dst)) := by
  have target : Function.update (tapes A B [] (b :: src) dst) (.inr none) src (.inr (some B.k₀)) = dst := by
    rw [scratch_tape]; exact init_at B dst
  change some (TM2.stepAux (instructions A B out inp .restore) _ (tapes A B [] (b :: src) dst)) = _
  simp only [instructions, TM2.stepAux, show tapes A B [] (b :: src) dst (.inr none) = b :: src from rfl,
    List.head?_cons, List.tail_cons, digit, Sum.elim_inr, id_eq, Option.isSome_some, Option.getD_some, Bool.cond_true, jump, target]
  rw [scratch_tape, restore_tape]
  rfl

theorem restore_last (dst : List (B.Γ B.k₀)) :
    (machine A B out inp).step (bridge A B .restore [] [] dst) =
      some (StackPhaseLink.image (secondPhase A B) (fun _ => []) (initList B dst)) := by
  rw [second_start]
  change some (TM2.stepAux (instructions A B out inp .restore) _ (tapes A B [] [] dst)) = _
  simp only [instructions, TM2.stepAux, show tapes A B [] [] dst (.inr none) = [] from rfl,
    List.head?_nil, List.tail_nil, digit, Sum.elim_inr, id_eq, Option.isSome_none, Bool.cond_false]
  rw [scratch_tape]

private theorem run_save (src : List (A.Γ A.k₁)) (scratch : List Bool) :
    RunsIn out inp (bridge A B .save src scratch []) (bridge A B .restore [] ((src.map out).reverse ++ scratch) []) (src.length + 1) := by
  induction src generalizing scratch with
  | nil => exact one (save_last scratch)
  | cons bit src ih =>
    have h := follow (one (save_step (out := out) (inp := inp) bit src scratch)) (ih (out bit :: scratch))
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (src.length + 1)] using h

private theorem run_restore (src : List Bool) (dst : List (B.Γ B.k₀)) :
    RunsIn out inp (bridge A B .restore [] src dst)
      (StackPhaseLink.image (secondPhase A B) (fun _ => []) (initList B (src.reverse.map inp.symm ++ dst))) (src.length + 1) := by
  induction src generalizing dst with
  | nil => exact one (restore_last dst)
  | cons bit src ih =>
    have h := follow (one (restore_step (out := out) (inp := inp) bit src dst)) (ih (inp.symm bit :: dst))
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (src.length + 1)] using h

theorem run_bridge (word : List Bool) :
    RunsIn out inp (bridge A B .save (word.map out.symm) [] [])
      (StackPhaseLink.image (secondPhase A B) (fun _ => []) (initList B (word.map inp.symm))) (2 * (word.length + 1)) := by
  have restored : (word.map out.symm).map out = word := by simp [List.map_map, Function.comp_def]
  have install := run_save (out := out) (inp := inp) (word.map out.symm) []
  simp only [restored, List.append_nil, List.length_map] at install
  have handoff := run_restore (out := out) (inp := inp) word.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at handoff
  rw [two_mul]
  exact follow install handoff

end NPOracle.BitMachineCompose
