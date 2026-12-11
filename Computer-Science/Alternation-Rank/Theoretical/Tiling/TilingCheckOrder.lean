import Theoretical.Tiling.TilingCheckStreamTMModel
import Theoretical.Tiling.TilingSignWordModel

namespace NPOracle.GridTiling

open TilingCheckStreamTM

private theorem pair_value (w d : Nat) (m : Matching) (j : Fin (d*d)) :
    (pairSlot w d m j).val = d + (matchingSlots m).val*(d*d) + j.val := by
  change d + (↑(finProdFinEquiv (finProdFinEquiv.symm j)) + (d*d) * (matchingSlots m).val) = _
  rw [Equiv.apply_symm_apply, Nat.mul_comm (d*d)]
  omega

private theorem order_ofFn {α : Type} (w d : Nat) (f : Fin (Fintype.card (Check d)) → α) :
    List.ofFn f =
      List.ofFn (fun j => f (identitySlot w d j)) ++
      TilingSignWord.matchingOrder.flatMap (fun m => List.ofFn fun j => f (pairSlot w d m j)) := by
  have card : Fintype.card (Check d) = d + 4*(d*d) := by simp [Check, Matching]
  let g (j : Fin (d+4*(d*d))) := f (Fin.cast card.symm j)
  have h := List.ofFn_congr card f
  change List.ofFn f = List.ofFn g at h
  rw [h, List.ofFn_add]
  have head : (fun j : Fin d => g (Fin.castLE (by omega) j)) = fun j => f (identitySlot w d j) := by
    funext j
    rfl
  rw [head]
  congr 1
  rw [List.ofFn_mul]
  simp only [List.ofFn_eq_map, List.flatMap_def]
  congr 1
  have order : TilingSignWord.matchingOrder = (List.finRange 4).map matchingSlots.symm := rfl
  rw [order, List.map_map]
  apply List.map_congr_left
  intro slot _
  apply List.map_congr_left
  intro j _
  congr 1
  apply Fin.ext
  change d + (slot.val * (d*d) + j.val) = (pairSlot w d (matchingSlots.symm slot) j).val
  rw [pair_value, Equiv.apply_symm_apply]
  omega

/-- The identity checks and the four matching blocks occur consecutively
in the standard layout, in the same order as the machine's rule scans. -/
theorem checkTests_order {w d : Nat} (T : Instance w d) (tile : Fin d) :
    (List.finRange (Fintype.card (Check d))).flatMap (TilingFormulaEncoding.checkTests T tile) =
      (List.finRange d).flatMap (fun j => TilingFormulaEncoding.checkTests T tile (identitySlot w d j)) ++
      TilingSignWord.matchingOrder.flatMap (fun m => (List.finRange (d*d)).flatMap (fun j =>
        TilingFormulaEncoding.checkTests T tile (pairSlot w d m j))) := by
  have h := congrArg (fun words : List (List Bool) => words.flatMap id)
    (order_ofFn w d (TilingFormulaEncoding.checkTests T tile))
  simpa only [List.flatMap_append, List.flatMap_assoc, List.ofFn_eq_map, List.flatMap_map, Function.comp_apply, id_eq] using h

end NPOracle.GridTiling
