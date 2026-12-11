import Theoretical.Machines.BitOracle.BitMachineCleanModel
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.BitMachineClean

open Turing StateTransition Polynomial

variable {M : FinTM2} {slots : List M.K}

private theorem work_image (c : M.Cfg) :
    StackPhaseLink.image (workPhase M slots) (fun _ => []) c =
      ⟨some (c.l.elim .startClear .work), .inl c.var, c.stk⟩ := by
  refine congrArg (TM2.Cfg.mk (some (c.l.elim .startClear .work : Label M.Λ slots.length)) (.inl c.var : M.σ ⊕ Bool)) ?_
  apply StackPhaseLink.place_agrees _ Function.injective_id
  · intro k; rfl
  · intro k missed
    exact False.elim (missed ⟨k, rfl⟩)

private theorem clear_image (c : StackClearTM.Cfg (Γ := M.Γ) slots) :
    StackPhaseLink.image (clearPhase M slots) (fun _ => []) c =
      ⟨some (c.l.elim .finish .clear), .inr c.var, c.stk⟩ := by
  refine congrArg (TM2.Cfg.mk (some (c.l.elim .finish .clear : Label M.Λ slots.length)) (.inr c.var : M.σ ⊕ Bool)) ?_
  apply StackPhaseLink.place_agrees _ Function.injective_id
  · intro k; rfl
  · intro k missed
    exact False.elim (missed ⟨k, rfl⟩)

private theorem init_work (data : List (M.Γ M.k₀)) :
    StackPhaseLink.image (workPhase M slots) (fun _ => []) (initList M data) = initList (machine M slots) data := by
  rw [work_image]
  refine congrArg (TM2.Cfg.mk (some (.work M.main : Label M.Λ slots.length)) (.inl M.initialState : M.σ ⊕ Bool)) ?_
  funext k
  by_cases equal : k = M.k₀
  · subst k
    exact (BitMachineCompose.init_at M data).trans (BitMachineCompose.init_at (machine M slots) data).symm
  · exact (BitMachineCompose.init_else M data equal).trans (BitMachineCompose.init_else (machine M slots) data equal).symm

private theorem start_clear (c : M.Cfg) (halted : c.l = none) :
    (machine M slots).step (StackPhaseLink.image (workPhase M slots) (fun _ => []) c) =
      some (StackPhaseLink.image (clearPhase M slots) (fun _ => []) (StackClearTM.ready slots 0 c.stk)) := by
  rw [work_image, clear_image, halted]
  rfl

private theorem finish_clearing (c : M.Cfg) :
    (machine M slots).step (StackPhaseLink.image (clearPhase M slots) (fun _ => []) (StackClearTM.final slots c.stk)) =
      some (⟨none, .inl M.initialState, StackClearTM.erased slots c.stk⟩ : Cfg M slots) := by
  rw [clear_image]
  rfl

private theorem membership_work (M : FinTM2) (k : M.K) : k ∈ workSlots M ↔ k ≠ M.k₁ := by
  classical
  simp [workSlots]

private theorem final_bank (M : FinTM2) (c : M.Cfg) :
    (⟨none, .inl M.initialState, StackClearTM.erased (workSlots M) c.stk⟩ : Cfg M (workSlots M)) =
      haltList (machine M (workSlots M)) (c.stk M.k₁) := by
  refine congrArg (TM2.Cfg.mk (none : Option (Label M.Λ (workSlots M).length)) (.inl M.initialState : M.σ ⊕ Bool)) ?_
  funext k
  by_cases eq : k = M.k₁
  · subst k
    have absent : M.k₁ ∉ workSlots M := by simp [membership_work]
    exact (ite_eq_right absent).trans (BitMachineCompose.halt_at (machine M (workSlots M)) (c.stk M.k₁)).symm
  · have hit := (membership_work M k).mpr eq
    exact (ite_eq_left hit).trans (BitMachineCompose.halt_else (machine M (workSlots M)) (c.stk M.k₁) eq).symm

private abbrev Runs (a b : Cfg M slots) (time : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine M slots).step a (some b) time)

private theorem one {a b : Cfg M slots} (h : (machine M slots).step a = some b) : Runs a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg M slots} {p q : Nat} (first : Runs a b p) (second : Runs b c q) : Runs a c (p + q) := by
  obtain ⟨first⟩ := first
  obtain ⟨second⟩ := second
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine M slots).step p q _ _ _ first second⟩

/-- Add an ordinary tape-clearing phase to an actual finite-word
computation. The resulting machine halts in mathlib's standard final
configuration and the extra clock is polynomial in the same input. -/
theorem clean_clock (M : FinTM2) (data : List (M.Γ M.k₀)) (target : M.Cfg) (time : Nat)
    (run : Nonempty (EvalsToInTime M.step (initList M data) (some target) time)) (halted : target.l = none) :
    Nonempty (TM2OutputsInTime (machine M (workSlots M)) data (some (target.stk M.k₁))
      (time + (workSlots M).length * (data.length + time * StackRunSize.machineBound M + 1) + 3)) := by
  let slots := workSlots M
  let initial := data.length + time * StackRunSize.machineBound M
  let _ := M.kFin
  let _ := M.kDecidableEq
  let _ := M.Γk₀Fin
  have length (k : M.K) : (target.stk k).length ≤ initial := by
    have bound := StackRunSize.length_after_run M run k
    have original : ((initList M data).stk k).length ≤ data.length := by
      by_cases same : k = M.k₀
      · subst k; rw [BitMachineCompose.init_at]
      · rw [BitMachineCompose.init_else M data same]; exact Nat.zero_le _
    exact bound.trans (Nat.add_le_add_right original _)
  have work := StackPhaseLink.embed_run (workPhase M slots) Function.injective_id (fun _ => rfl)
    (fun _ => []) M.m (instructions M slots) (fun _ => rfl) run
  have clear := StackPhaseLink.embed_run (clearPhase M slots) Function.injective_id (fun _ => rfl)
    (fun _ => []) (StackClearTM.instructions slots) (instructions M slots) (fun _ => rfl)
    (StackClearTM.run_clear slots M.k₀ M.k₁ target.stk initial length)
  have complete := follow (slots := slots)
    (follow (follow work (one (start_clear (slots := slots) target halted))) clear)
    (one (finish_clearing (slots := slots) target))
  have spent : time + 1 + (slots.length * (initial + 1) + 1) + 1 =
      time + slots.length * (initial + 1) + 3 := by omega
  rw [spent, init_work, final_bank] at complete
  exact complete

end NPOracle.BitMachineClean
