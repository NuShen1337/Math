import Theoretical.Foundations.TwoPlayers.SeparateInput
import Paper.Foundations.GameCoding.HaltingGraphs
import Paper.Foundations.EffectiveCuts.BranchValue
import Theoretical.Foundations.OracleValues.ReadCompare

/-! # From an effective constant-gap family to the two numerical readings -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

theorem MIPHalting.numeric (h : MIPHalting) :
    ∃ F, Uniform F ∧ ∀ e, 0 < F.m e ∧ 0 < (F.table e).n ∧
      (Halt e → (F.table e).A = (F.m e:ℝ) ∧ (F.table e).a = (F.m e:ℝ)) ∧
      (¬Halt e → (F.table e).a ≤ (F.m e:ℝ)-1/2) := by
  obtain ⟨H,hh,he⟩ := h.games
  refine ⟨H.samples,hh.uniform,fun e => ⟨Nat.succ_pos _,Nat.succ_pos _,?_⟩⟩
  obtain ⟨hy,hn⟩ := (H.arena e).halting_signal e (he e).2.1 (he e).2.2
  dsimp only [Games.samples,Graph.a,Graph.A]
  rw [label_strict,label_soft]
  exact ⟨hy,fun hf => (hn hf).2⟩

theorem MIPHalting.doubled (h : MIPHalting) :
    ∃ F, Uniform F ∧ ∀ e, 0 < F.m e ∧ (F.table e).a ≤ F.m e ∧
      (Halt e → (F.table e).A = (F.m e:ℝ) ∧ (F.table e).a = (F.m e:ℝ)) ∧
      (¬Halt e → (F.table e).a ≤ (F.m e:ℝ)-1) := by
  obtain ⟨F,hu,he⟩ := h.numeric
  let J : Samples := ⟨fun e => (F.table e).copies 2,fun e => 2*F.m e⟩
  refine ⟨J,⟨hu.graph.copies (.const 2),(Run.const 2).nmul hu.count⟩,fun e => ?_⟩
  obtain ⟨hp,_,hy,hn⟩ := he e
  dsimp only [J]
  rw [Graph.copies_soft,Graph.copies_strict]
  push_cast
  refine ⟨by positivity,?_,fun hh => ?_,fun hh => ?_⟩
  · by_cases hh : Halt e
    · rw [(hy hh).2]
    · linarith [hn hh]
  · rw [(hy hh).1,(hy hh).2]
    exact ⟨rfl,rfl⟩
  · linarith [hn hh]

end BoundaryDomains.Effective
