import Theoretical.Machines.BitOracle.BitOracleReplayTMModel
import Theoretical.Machines.BitOracle.BitOracleReplay
import Theoretical.Machines.BitOracle.BitMachineClean

namespace NPOracle.BitOracleReplayTM

open Turing StateTransition BitOracleTime BitOracleReplay

variable (M : Machine) (mode : Bool)

abbrev RunsIn (a b : Cfg M) (n : Nat) :=
  Nonempty (EvalsToInTime (machine M mode).step a (some b) n)

theorem one {a b : Cfg M} (h : (machine M mode).step a = some b) : RunsIn M mode a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow {a b c : Cfg M} {m n : Nat} (h : RunsIn M mode a b m) (g : RunsIn M mode b c n) :
    RunsIn M mode a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine M mode).step m n a b (some c) h g⟩

theorem widen {a b : Cfg M} {m n : Nat} (h : RunsIn M mode a b m) (bound : m ≤ n) :
    RunsIn M mode a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans bound⟩⟩

theorem refl (a : Cfg M) : RunsIn M mode a a 0 := ⟨⟨⟨0,rfl⟩,le_rfl⟩⟩

private theorem inj : Function.Injective (phase M).slot := fun _ _ => Sum.inl.inj

private theorem installed (w : Work M) (rest : List Bool) :
    StackPhaseLink.place (phase M) (bank M (fun _ => []) rest [] [] []) w = bank M w rest [] [] [] := by
  apply StackPhaseLink.place_agrees _ (inj M)
  · exact fun _ => rfl
  · rintro (k | k) outside
    · exact False.elim (outside ⟨k,rfl⟩)
    · cases k <;> rfl

private theorem simulate_aux (q : TM2.Stmt M.base.Γ M.base.Λ M.base.σ) (r : M.base.σ) (w : Work M)
    (rest : List Bool) :
    TM2.stepAux (StackPhaseLink.code (phase M) q) (r,none) (bank M w rest [] [] []) =
      playing M (TM2.stepAux q r w) rest := by
  have h := StackPhaseLink.code_aux (phase M) (inj M) (fun _ => rfl)
    (bank M (fun _ => []) rest [] [] []) q r w
  unfold StackPhaseLink.image at h
  rw [installed,installed] at h
  have label (l : Option M.base.Λ) : l.elim (phase M).stop (phase M).label = .simulate l := by
    cases l <;> rfl
  rw [label] at h
  exact h

theorem drop_input (w : Work M) (input count rev out rest : List Bool) :
    Function.update (bank M w input count rev out) (.inr .input) rest = bank M w rest count rev out := by
  funext k; rcases k with (k|k)
  · rfl
  · cases k <;> rfl

theorem play_one (c : M.base.Cfg) (b : Bool) (rest : List Bool) :
    (machine M mode).step (playing M c (b::rest)) = some (playing M (advance M c b) rest) := by
  change TM2.step (instructions M mode) _ = _
  obtain ⟨l,r,w⟩ := c
  cases l with
  | none =>
    cases b <;> simp [TM2.step,TM2.stepAux,instructions,playing,config,
      pop,bit,resume,jump,clean,advance,bank,drop_input]
  | some l =>
    cases b <;> simp [TM2.step,TM2.stepAux,instructions,playing,config,
      pop,bit,resume,clean,advance,bank,drop_input] <;> exact simulate_aux M _ _ _ _

theorem play_all (c : M.base.Cfg) (bits : List Bool) :
    RunsIn M mode (playing M c bits) (playing M (bits.foldl (advance M) c) []) bits.length := by
  induction bits generalizing c with
  | nil => exact refl M mode _
  | cons b bits ih =>
    rw [List.foldl_cons,List.length_cons,Nat.add_comm]
    exact follow M mode (one M mode (play_one M mode c b bits)) (ih _)

end NPOracle.BitOracleReplayTM
