import Theoretical.Bounds.Petersen.FrameColumns
import Theoretical.Bounds.Petersen.PairClique

/-! # Disjoint coordinates and repeated orthogonal copies -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset
open scoped Matrix Classical

variable {q l : ℕ} {i j : Fin (10^q)}

theorem column_injective (i : Fin (10^q)) : Function.Injective (column q i) := by
  intro a b hab
  have h := (tuples 5 q).symm.injective hab
  exact (tuples 2 q).injective (funext fun s => pick_injective _ (congrFun h s))

theorem separate_column (hne : i ≠ j) (hp : 0 < tensor q i j) (a b : Fin (2^q)) :
    column q i a ≠ column q j b := by
  intro he
  have h := (tuples 5 q).symm.injective he
  apply hne
  apply (tuples 10 q).injective
  funext s
  by_contra hs
  exact (separate hs).mp (tensor_support.mp hp s) _ _ (congrFun h s)

theorem repeated_injective (l : ℕ) (i : Fin (10^q)) :
    Function.Injective (repeatedColumn q l i) := by
  intro a b h
  obtain ⟨hf,hs⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
  exact finProdFinEquiv.symm.injective (Prod.ext hf (column_injective i hs))

theorem tensor_frames (K : Type) [RCLike K] (q l : ℕ) :
    ∃ X : Fin (10^q) → Block K (l*5^q) (l*2^q), (∀ i, (X i)ᴴ * X i = 1) ∧
      ∀ i j, i ≠ j → 0 < tensor q i j → (X i)ᴴ * X j = 0 := by
  obtain ⟨X,hX,ho⟩ := coordinate_frames K (repeatedColumn q l) (repeated_injective l)
  refine ⟨X,hX,fun i j hij hp => ho i j (fun a b hab => ?_)⟩
  exact separate_column hij hp _ _ (Prod.mk.inj (finProdFinEquiv.injective hab)).2

end BoundaryDomains.Bounds.Petersen
