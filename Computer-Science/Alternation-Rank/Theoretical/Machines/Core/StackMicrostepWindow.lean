import Theoretical.Machines.Core.StackMicrostepWindowModel

namespace NPOracle.StackMicrostep

open GridTiling.TapeWindow

variable {K : Type} {Γ : K → Type} {n : Nat} [DecidableEq K]

omit [DecidableEq K] in
theorem first_column_heads (tapes : Stacks Γ) :
    stackColumns tapes (0 : Fin (n + 1)) = fun k => (tapes k).head? := by
  funext k
  change (tapes k)[0]? = _
  cases tapes k <;> rfl

theorem fits_east_iff (action : StackAction Γ) (tapes : Stacks Γ) (fit : fitsColumns tapes n) :
    action.fitsEast (stackColumns tapes (Fin.last n)) ↔ fitsColumns (action.apply tapes) n := by
  cases action with
  | keep => exact iff_of_true trivial fit
  | pop k =>
    refine iff_of_true trivial (fun slot => ?_)
    by_cases same : slot = k
    · subst slot
      have shorter : (tapes k).tail.length ≤ (tapes k).length := by
        cases tapes k <;> simp
      simpa only [StackAction.apply, Function.update_self] using shorter.trans (fit k)
    · simpa [StackAction.apply, Function.update_of_ne same] using fit slot
  | push k symbol =>
    change (tapes k)[n]? = none ↔ _
    rw [List.getElem?_eq_none_iff]
    constructor
    · intro h slot
      by_cases same : slot = k
      · subst slot
        simpa only [StackAction.apply, Function.update_self, List.length_cons] using Nat.succ_le_succ h
      · simpa [StackAction.apply, Function.update_of_ne same] using fit slot
    · intro h
      simpa only [StackAction.apply, Function.update_self, List.length_cons, Nat.add_le_add_iff_right] using h k

/-- A three-cell window implements exactly one operation of the actual
stack machine. The stack-size invariant handles the eastmost pop. -/
theorem local_write_correct (action : StackAction Γ) (tapes : Stacks Γ) (fit : fitsColumns tapes n)
    (i : Fin (n + 1)) :
    action.localWrite (atCell (stackColumns tapes) i) = stackColumns (action.apply tapes) i := by
  funext slot
  cases action with
  | keep => rfl
  | push k symbol =>
    by_cases same : slot = k
    · subst slot
      simp only [StackAction.localWrite, StackAction.apply, Function.update_self, stackColumns,
        atCell, List.getElem?_cons]
      by_cases start : i.val = 0
      · simp [start]
      · have inside : 0 < i.val := by omega
        simp [start, inside, stackColumns]
    · simp [StackAction.localWrite, StackAction.apply, stackColumns, atCell, Function.update_of_ne same]
  | pop k =>
    by_cases same : slot = k
    · subst slot
      simp only [StackAction.localWrite, StackAction.apply, Function.update_self, stackColumns,
        atCell, List.getElem?_tail]
      by_cases inside : i.val + 1 < n + 1
      · simp [inside, stackColumns]
      · have no : (tapes k).length ≤ i.val + 1 := (fit k).trans (by omega)
        simp [inside, List.getElem?_eq_none no]
    · simp [StackAction.localWrite, StackAction.apply, stackColumns, atCell, Function.update_of_ne same]

omit [DecidableEq K] in
theorem stack_columns_injective {a b : Stacks Γ} (fa : fitsColumns a n) (fb : fitsColumns b n)
    (same : (stackColumns a : Fin (n + 1) → Column Γ) = stackColumns b) : a = b := by
  funext k
  apply List.ext_getElem?
  intro i
  by_cases h : i < n + 1
  · exact congrFun (congrFun same ⟨i, h⟩) k
  · rw [List.getElem?_eq_none (by have := fa k; omega), List.getElem?_eq_none (by have := fb k; omega)]

end NPOracle.StackMicrostep
