import Theoretical.Foundations.TapeComposition.RelocatedStacks
import Statement.Foundations.TapeComposition.SplicedMachine

/-! # The shared word passes between the two programs without copying -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {M N : FinTM2} (e : N.Γ N.k₀ ≃ M.Γ M.k₁)

theorem initial_word (A : FinTM2) (s : List (A.Γ A.k₀)) :
    initList A s = ⟨some A.main,A.initialState,
      Function.update (fun i => ([] : List (A.Γ i))) A.k₀ s⟩ := by
  unfold initList
  congr 1
  funext i
  split
  · rename_i h
    subst i
    rw [Function.update_self]
    rfl
  · rename_i h
    rw [Function.update_of_ne h]

theorem final_word (A : FinTM2) (s : List (A.Γ A.k₁)) :
    haltList A s = ⟨none,A.initialState,
      Function.update (fun i => ([] : List (A.Γ i))) A.k₁ s⟩ := by
  unfold haltList
  congr 1
  funext i
  split
  · rename_i h
    subst i
    rw [Function.update_self]
    rfl
  · rename_i h
    rw [Function.update_of_ne h]

theorem first_inj (A B : FinTM2) : Function.Injective (firstPort A B).wire := by
  exact Sum.inl_injective

theorem second_inj : Function.Injective (secondPort e).wire := by
  intro i j h
  change (socket e i).1 = (socket e j).1 at h
  unfold socket at h
  split at h <;> split at h
  · exact ‹i = N.k₀›.trans ‹j = N.k₀›.symm
  · contradiction
  · contradiction
  · exact congrArg Subtype.val (Sum.inr.inj h)

theorem start_port (s : List (M.Γ M.k₀)) :
    (firstPort M N).lift (initList M s) = initList (splice e) s := by
  erw [initial_word,initial_word]
  unfold Relocation.lift
  dsimp only
  rw [Relocation.stacks_update _ (first_inj M N),Relocation.stacks_empty]
  have h : s.map ((firstPort M N).letters M.k₀) = s := List.map_id _
  rw [h]
  rfl

theorem handoff (s : List (N.Γ N.k₀)) :
    (firstPort M N).lift (haltList M (s.map e)) =
      (secondPort e).lift (initList N s) := by
  rw [final_word,initial_word]
  unfold Relocation.lift
  dsimp only
  rw [Relocation.stacks_update _ (first_inj M N),Relocation.stacks_update _ (second_inj e),
    Relocation.stacks_empty,Relocation.stacks_empty]
  have h : (s.map e).map ((firstPort M N).letters M.k₁) = s.map e := List.map_id _
  rw [h]
  have he : socket e N.k₀ = ⟨.inl M.k₁,e⟩ := by
    rw [socket,dite_eq_left rfl]
  exact congrArg (fun t : Σ i, N.Γ N.k₀ ≃ symbol M N i =>
    (⟨some (.inr N.main),(M.initialState,N.initialState),
      Function.update (fun _ => []) t.1 (s.map t.2)⟩ :
        Cfg (symbol M N) (M.Λ ⊕ N.Λ) (M.σ × N.σ))) he.symm

theorem end_port (s : List (N.Γ N.k₁)) :
    (secondPort e).lift (haltList N s) =
      haltList (splice e) (s.map ((secondPort e).letters N.k₁)) := by
  rw [final_word,final_word]
  unfold Relocation.lift
  dsimp only
  rw [Relocation.stacks_update _ (second_inj e),Relocation.stacks_empty]
  rfl

end BoundaryDomains.FiniteTape
