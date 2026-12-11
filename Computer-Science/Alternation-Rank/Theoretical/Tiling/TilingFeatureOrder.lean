import Theoretical.Tiling.TilingKeyAddressTMModel
import Theoretical.Tiling.TilingSignWordModel

namespace NPOracle.GridTiling

def realMarkSlot (w d : Nat) : Fin (Fintype.card (Feature w)) :=
  (standardLayout w d).feature (.inl ())

def presenceSlot (w d : Nat) (m : Matching) : Fin (Fintype.card (Feature w)) :=
  (standardLayout w d).feature (.inr (m, .inl ()))

def keySlot (w d : Nat) (m : Matching) (column : Bool) (j : Fin w) : Fin (Fintype.card (Feature w)) :=
  (standardLayout w d).feature (.inr (m, .inr (TilingKeyAddressTM.address column j)))

private theorem block_ofFn {α : Type} (w d : Nat) (m : Matching)
    (f : Fin (Fintype.card (Feature w)) → α) (g : Fin (1 + (w+w)) → α)
    (h : ∀ j, g j = f ((standardLayout w d).feature
      (.inr (m, ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin (w+w)))).trans finSumFinEquiv).symm j)))) :
    List.ofFn g = f (presenceSlot w d m) ::
      (List.ofFn (fun j => f (keySlot w d m false j)) ++ List.ofFn (fun j => f (keySlot w d m true j))) := by
  rw [List.ofFn_add]
  have head : List.ofFn (fun j : Fin 1 => g (Fin.castLE (by omega) j)) = [f (presenceSlot w d m)] := by
    rw [List.ofFn_succ, List.ofFn_zero]
    congr 1
    exact h _
  rw [head, List.singleton_append]
  congr 1
  rw [List.ofFn_add]
  have left : (fun j : Fin w => g (Fin.natAdd 1 (Fin.castLE (by omega) j))) =
      fun j => f (keySlot w d m false j) := by
    funext j
    rw [h]
    simp [keySlot, TilingKeyAddressTM.address, -Fin.natAdd_eq_addNat]
    rfl
  have right : (fun j : Fin w => g (Fin.natAdd 1 (Fin.natAdd w j))) =
      fun j => f (keySlot w d m true j) := by
    funext j
    rw [h]
    simp [keySlot, TilingKeyAddressTM.address, -Fin.natAdd_eq_addNat]
  rw [left, right]

private theorem order_ofFn {α : Type} (w d : Nat) (f : Fin (Fintype.card (Feature w)) → α) :
    List.ofFn f =
      f (realMarkSlot w d) ::
        TilingSignWord.matchingOrder.flatMap (fun m => f (presenceSlot w d m) ::
          (List.ofFn (fun j => f (keySlot w d m false j)) ++ List.ofFn (fun j => f (keySlot w d m true j)))) := by
  have card : Fintype.card (Feature w) = 1+4*(1+(w+w)) := by simp [Feature, Matching]
  let g (j : Fin (1+4*(1+(w+w)))) := f (Fin.cast card.symm j)
  have h := List.ofFn_congr card f
  change List.ofFn f = List.ofFn g at h
  rw [h, List.ofFn_add]
  have head : List.ofFn (fun j : Fin 1 => g (Fin.castLE (by omega) j)) = [f (realMarkSlot w d)] := by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [head, List.singleton_append]
  congr 1
  rw [List.ofFn_mul]
  simp only [List.ofFn_eq_map, List.flatMap_def]
  congr 1
  have order : TilingSignWord.matchingOrder = (List.finRange 4).map matchingSlots.symm := rfl
  rw [order, List.map_map]
  apply List.map_congr_left
  intro m _
  let dim := 1+(w+w)
  let group (j : Fin dim) := g (Fin.natAdd 1 ⟨m.val*dim+j.val, by
    have h := Nat.add_lt_add_left j.isLt (m.val*dim)
    exact h.trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ m.isLt)⟩)
  change List.map group (List.finRange dim) = _
  have hg := block_ofFn w d (matchingSlots.symm m) f group (fun j => by
    unfold group g
    congr 1
    apply Fin.ext
    let key := (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin (w+w)))).trans finSumFinEquiv
    change 1 + (m.val*dim+j.val) =
      1 + ((key (key.symm j)).val + dim*(matchingSlots (matchingSlots.symm m)).val)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Nat.mul_comm dim]
    omega)
  simpa only [List.ofFn_eq_map, dim, Function.comp_apply] using hg

theorem featureTests_order {w d : Nat} (T : Instance w d) :
    (List.finRange (Fintype.card (Feature w))).flatMap (TilingFormulaEncoding.featureTests T) =
      TilingFormulaEncoding.featureTests T (realMarkSlot w d) ++ TilingSignWord.matchingOrder.flatMap (fun m =>
        TilingFormulaEncoding.featureTests T (presenceSlot w d m) ++
          (List.finRange w).flatMap (fun j => TilingFormulaEncoding.featureTests T (keySlot w d m false j)) ++
          (List.finRange w).flatMap (fun j => TilingFormulaEncoding.featureTests T (keySlot w d m true j))) := by
  have h := congrArg (fun words : List (List Bool) => words.flatMap id)
    (order_ofFn w d (TilingFormulaEncoding.featureTests T))
  simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_assoc, List.ofFn_eq_map,
    List.flatMap_map, Function.comp_apply, id_eq, List.append_assoc] using h

end NPOracle.GridTiling
