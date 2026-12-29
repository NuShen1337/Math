import Statement.Foundations.TapeComposition.TapeRelocation

/-! # Reading and updating an injected family of stacks -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {K J Λ L σ V : Type} {Γ : K → Type} {Δ : J → Type}
variable (R : Relocation Γ Λ σ Δ L V)

theorem Relocation.stacks_at (hw : Function.Injective R.wire)
    (s : ∀ i, List (Γ i)) (k : K) :
    R.stacks s (R.wire k) = (s k).map (R.letters k) := by
  have h : ∃ i, R.wire i = R.wire k := ⟨k,rfl⟩
  rw [Relocation.stacks,dite_eq_left h]
  have aux (i : K) (e : R.wire i = R.wire k) :
      R.word s i (R.wire k) e = (s k).map (R.letters k) := by
    obtain rfl := hw e
    rfl
  exact aux _ _

theorem Relocation.stacks_empty :
    R.stacks (fun _ => []) = fun _ => [] := by
  funext j
  rw [Relocation.stacks]
  split
  · have aux (i : K) (e : R.wire i = j) : R.word (fun _ => []) i j e = [] := by
      subst j
      rfl
    exact aux _ _
  · rfl

theorem Relocation.stacks_update [DecidableEq K] [DecidableEq J]
    (hw : Function.Injective R.wire) (s : ∀ i, List (Γ i)) (i : K) (xs : List (Γ i)) :
    R.stacks (Function.update s i xs) =
      Function.update (R.stacks s) (R.wire i) (xs.map (R.letters i)) := by
  funext j
  by_cases h : ∃ k, R.wire k = j
  · obtain ⟨k,rfl⟩ := h
    rw [R.stacks_at hw]
    by_cases e : k = i
    · subst k
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne e,Function.update_of_ne (hw.ne e),R.stacks_at hw]
  · have he : j ≠ R.wire i := fun e => h ⟨i,e.symm⟩
    rw [Function.update_of_ne he,Relocation.stacks,Relocation.stacks,dite_eq_right h,dite_eq_right h]

theorem Relocation.stacks_top (hw : Function.Injective R.wire)
    (s : ∀ i, List (Γ i)) (k : K) :
    (R.stacks s (R.wire k)).head?.map (R.letters k).symm = (s k).head? := by
  rw [R.stacks_at hw]
  cases s k <;> simp

end BoundaryDomains.FiniteTape
