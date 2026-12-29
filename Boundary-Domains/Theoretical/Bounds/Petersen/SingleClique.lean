import Theoretical.Bounds.Petersen.SingleWeights

/-! # Each coordinate of a clique uses at most two pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Finset

theorem no_triangle : ∀ i j k : Fin 10, i ≠ j → i ≠ k → j ≠ k →
    0 < single i j → 0 < single i k → single j k = 0 := by
  decide

theorem pair_bound {A : Finset (Fin 10)}
    (hA : ∀ i ∈ A, ∀ j ∈ A, 0 < single i j) : A.card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp h
  exact (hA j hj k hk).ne' (no_triangle i j k hij hik hjk (hA i hi j hj) (hA i hi k hk))

theorem two_options : ∀ i j : Fin 2, 0 < single (optionPair i) (optionPair j) := by
  decide

theorem option_injective : Function.Injective optionPair := by
  exact (by decide : ∀ i j : Fin 2, optionPair i = optionPair j → i = j)

theorem pick_injective (i : Fin 10) : Function.Injective (pick i) := by
  exact (by decide : ∀ j : Fin 10, ∀ a b, pick j a = pick j b → a = b) i

end BoundaryDomains.Bounds.Petersen
