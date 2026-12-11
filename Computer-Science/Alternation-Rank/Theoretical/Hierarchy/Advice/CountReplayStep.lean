import Theoretical.Hierarchy.Advice.CountReplayModel
import Theoretical.Machines.BitOracle.BitOracleReplaceBridge
import Theoretical.Machines.BitOracle.BitOracleTrace
import Theoretical.Machines.BitOracle.BitOracleReplayModel

namespace NPOracle.CountReplay

open Turing StateTransition BitOracleTime BitOracleReplay
open BitOracleReplace (Segment)
open BitMachineCompose (init_at init_else)

variable (M : BitValueOracleTime.Machine) (O : List Bool → Bool)

abbrev Runs := Segment ((machine M).step O)

theorem command (l : Label M) (v : M.σ) (w : Work M) (buf q : List Bool)
    (h : calls M l = false := by rfl) :
    (machine M).step O (stage M l v w buf q) =
      some (TM2.stepAux (instructions M l) (v,none) (bank M w buf q)) := by
  change (if calls M l then _ else _) = _
  simp only [h,Bool.false_eq_true,↓reduceIte]
  rfl

theorem request (l : Label M) (v : M.σ) (w : Work M) (q : List Bool)
    (h : calls M l = true := by rfl) :
    (machine M).step O (stage M l v w [] q) =
      some (TM2.stepAux (resume M l (O q)) (v,none) (bank M w [] q)) := by
  change (if calls M l then some (TM2.stepAux (resume M l (O (q.map (Equiv.refl Bool))))
    (v,none) (bank M w [] q)) else _) = _
  simp [h]

theorem work (w : Work M) (idx rev : List Bool) (k : M.K) (xs : List (M.Γ k)) :
    letI := M.kDecidableEq
    Function.update (bank M w idx rev) (.inl k) xs =
      bank M (Function.update w k xs) idx rev := by
  let _ := M.kDecidableEq
  funext j
  cases j with
  | inl j =>
    by_cases e : j = k
    · subst j; simp [bank]
    · simp [Function.update,e,bank]
  | inr j => cases j <;> rfl

theorem buffer (w : Work M) (idx rev xs : List Bool) :
    Function.update (bank M w idx rev) (.inr false) xs = bank M w xs rev := by
  funext j
  rcases j with (j|(_|_)) <;> rfl

theorem packet (w : Work M) (idx rev xs : List Bool) :
    Function.update (bank M w idx rev) (.inr true) xs = bank M w idx xs := by
  funext j
  rcases j with (j|(_|_)) <;> rfl

private theorem placed (t : Work M) :
    StackPhaseLink.place (phase M) (fun _ => []) t = bank M t [] [] := by
  apply StackPhaseLink.place_agrees _ (fun _ _ => Sum.inl.inj)
  · exact fun _ => rfl
  · rintro (j|j) outside
    · exact False.elim (outside ⟨j,rfl⟩)
    · cases j <;> rfl

attribute [local instance] FinTM2.kDecidableEq

theorem perform (op : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (w : Work M) :
    TM2.stepAux (StackPhaseLink.code (phase M) op) (v,none) (bank M w [] []) =
      image M (TM2.stepAux op v w) := by
  have sim := StackPhaseLink.code_aux (phase M) (fun _ _ => Sum.inl.inj) (fun _ => rfl)
    (fun _ => []) op v w
  unfold StackPhaseLink.image at sim
  rw [placed,placed] at sim
  exact sim

theorem start (s : List Bool) : initial (machine M) s =
    image M (initList M.toFinTM2 (s.map M.inputAlphabet.symm)) := by
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k
  change Stack M at k
  cases k with
  | inl k =>
    by_cases e : k = M.k₀
    · subst k
      exact (init_at (machine M).base _).trans (init_at M.toFinTM2 _).symm
    · have ne : Sum.inl k ≠ (machine M).base.k₀ := fun eq => e (Sum.inl.inj eq)
      exact (init_else (machine M).base _ ne).trans (init_else M.toFinTM2 _ e).symm
  | inr k => cases k <;> rfl

end NPOracle.CountReplay
