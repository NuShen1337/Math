import Theoretical.Foundations.FiniteTape.OnePrunedStep

/-! # The restricted machine follows the original computation for the identical step count -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2 Finset FiniteTest
open scoped Classical

variable {K Λ σ : Type} {Γ : K → Type} {s : Finset (Σ k, Γ k)} {k : K}
variable {A B : Type} {u : A → List Bool} {v : B → List Bool} {f : A → B}

variable (M : FinTM2) {S : Finset (Σ i, M.Γ i)}
  (hp : ∀ a, @pushSet _ _ _ _ M.σFin (M.m a) ⊆ S)

theorem erase_step (c : Option (restrict M S hp).Cfg) :
    Option.map erase (flip bind (restrict M S hp).step c) =
      flip bind M.step (Option.map erase c) := by
  let _ := M.σFin
  rcases c with _|⟨_|l,a,T⟩
  · rfl
  · rfl
  · exact congrArg some (one_step (M.m l) (hp l) a T)

theorem many_steps (c : Option (restrict M S hp).Cfg) (n : ℕ) :
    Option.map erase ((flip bind (restrict M S hp).step)^[n] c) =
      (flip bind M.step)^[n] (Option.map erase c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    erw [Function.iterate_succ_apply',erase_step,ih,Function.iterate_succ_apply']

theorem erase_init (h : ∀ x : M.Γ M.k₀, Sigma.mk M.k₀ x ∈ S)
    (xs : List (M.Γ M.k₀)) :
    erase (initList (restrict M S hp) (xs.map (io h).symm)) = initList M xs := by
  unfold erase
  congr 1
  funext i
  dsimp only [forget,initList,restrict]
  split
  · rename_i e
    subst i
    change (xs.map (io h).symm).map Subtype.val = xs
    rw [List.map_map]
    exact List.map_id _
  · rfl

theorem erase_halt (h : ∀ x : M.Γ M.k₁, Sigma.mk M.k₁ x ∈ S)
    (xs : List (M.Γ M.k₁)) :
    erase (haltList (restrict M S hp) (xs.map (io h).symm)) = haltList M xs := by
  unfold erase
  congr 1
  funext i
  dsimp only [forget,haltList,restrict]
  split
  · rename_i e
    subst i
    change (xs.map (io h).symm).map Subtype.val = xs
    rw [List.map_map]
    exact List.map_id _
  · rfl

end BoundaryDomains.FiniteTape
