import Theoretical.Hierarchy.Toda.TodaCountCircuitModel
import Theoretical.Hierarchy.Toda.TodaCountBits
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Theoretical.Hierarchy.Field.ResidueInterpolationTM
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.TodaCountLift

open UnboundedFormula BinaryResidue

private theorem fourth_and_first {A : Type} (f : Fin 4 → A) (p : A → Bool) :
    (List.ofFn f).all p = ((List.ofFn fun i : Fin 3 => f i.castSucc).all p && p (f (Fin.last 3))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.forall_mem_ofFn_iff, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last 3)⟩, fun ⟨h, last⟩ => Fin.lastCases last h⟩

private theorem all_eval_bool {α : Type} {n : Nat} (x : α → Bool) (p : Fin n → UnboundedFormula α) :
    (all p).eval x = (List.ofFn fun i => (p i).eval x).all id := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval_all, List.all_eq_true, List.forall_mem_ofFn_iff, id_eq]

private theorem move_first_checks (tag first last blank permitted : Bool) :
    (first && (if tag then permitted && last else blank)) =
      (if tag then permitted && (first && last) else first && blank) := by
  cases tag <;> cases first <;> cases last <;> cases blank <;> cases permitted <;> decide

theorem expanded_formula_eval {α : Type} {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf)))
    (outerWires : Fin outer → α) (values : α → Bool) (levels : Nat) (wires : Fin (reservedBits leaf levels) → α) :
    (expandedFormula verify outerWires levels wires).eval values =
      checkReserved (fun x => verify.eval (Fin.addCases (fun i => values (outerWires i)) x))
        levels (fun j => values (wires j)) := by
  induction levels with
  | zero =>
    rw [expandedFormula, rename_inputs_eval, checkReserved]
    congr 1
    let baseWires : Fin leaf → α := wires
    change (fun i => values (Fin.addCases outerWires baseWires i)) =
      (fun i => Fin.addCases (fun i => values (outerWires i)) (fun j => values (baseWires j)) i)
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [Fin.addCases_left, Fin.addCases_right]
  | succ levels ih =>
    let tag (i : Fin 3) := values (wires (finSumFinEquiv (.inl i)))
    let child (i : Fin 4) (j : Fin (reservedBits leaf levels)) := wires (finSumFinEquiv (.inr (finProdFinEquiv (i, j))))
    let p (x : Transcript (reservedBits leaf levels)) := checkReserved
      (fun x => verify.eval (Fin.addCases (fun i => values (outerWires i)) x)) levels x
    let children (i : Fin 4) (j : Fin (reservedBits leaf levels)) := values (child i j)
    rw [expandedFormula, checkReserved, eval_both, eval_select, eval_both, eval_neg, eval_both]
    simp only [eval_input, all_eval_bool, eval_neg, ih]
    change ((List.ofFn fun i : Fin 3 => p (children i.castSucc)).all id &&
      (if tag 0 then !(tag 1 && tag 2) && p (children (Fin.last 3)) else
        (List.ofFn fun j => !(children (Fin.last 3) j)).all id)) = branchCheck p tag children
    have fold : (List.ofFn fun i : Fin 3 => p (children i.castSucc)).all id =
        (List.ofFn fun i : Fin 3 => children i.castSucc).all p := by
      change (List.ofFn (p ∘ fun i : Fin 3 => children i.castSucc)).all id = _
      rw [← List.map_ofFn]
      simp only [List.all_map, Function.comp_def, id_eq]
    have pin : (List.ofFn fun j => !(children (Fin.last 3) j)).all id =
        (List.ofFn (children (Fin.last 3))).all (!·) := by
      change (List.ofFn (Bool.not ∘ children (Fin.last 3))).all id = _
      rw [← List.map_ofFn]
      simp only [List.all_map, Function.comp_def, id_eq]
    rw [fold, pin, branchCheck, fourth_and_first children p]
    exact move_first_checks _ _ _ _ _

private def splitInput (outer rest : Nat) : Transcript (outer + rest) ≃ Transcript outer × Transcript rest where
  toFun x := (fun i => x (i.castAdd rest), fun i => x (i.natAdd outer))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by funext i; refine Fin.addCases ?_ ?_ i <;> simp
  right_inv p := by apply Prod.ext <;> funext i <;> simp

private theorem exact_count_circuit {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf))) (levels : Nat) :
    exactCount (countWord verify levels) =
      eventCount (Transcript outer × Transcript (reservedBits leaf levels))
        (fun data => outerCheckReserved levels (fun a w => verify.eval (Fin.addCases a w)) data = true) := by
  rw [countWord, exactCount, read_parity_circuit_encode]
  let e := splitInput outer (reservedBits leaf levels)
  let p (bits : Transcript (outer + reservedBits leaf levels)) := (countCircuit verify levels).eval bits = true
  let q (data : Transcript outer × Transcript (reservedBits leaf levels)) :=
    outerCheckReserved levels (fun a w => verify.eval (Fin.addCases a w)) data = true
  have he (bits : Transcript (outer + reservedBits leaf levels)) : p bits ↔ q (e bits) := by
    unfold p q countCircuit
    rw [BooleanCircuit.eval_ofFormula, expanded_formula_eval]
    rfl
  let f : {bits // p bits} ≃ {data // q data} :=
    { toFun := fun bits => ⟨e bits.val, (he bits.val).mp bits.property⟩
      invFun := fun data => ⟨e.symm data.val, (he _).mpr (by rw [e.apply_symm_apply]; exact data.property)⟩
      left_inv := fun bits => Subtype.ext (e.symm_apply_apply bits.val)
      right_inv := fun data => Subtype.ext (e.apply_symm_apply data.val) }
  change eventCount _ p = eventCount _ q
  rw [eventCount_card, eventCount_card, Nat.card_congr f]

/-- A literal standalone circuit word is enough for the single exact
count, and the decoder returns the number of outer assignments where the
inner formula has an odd number of satisfying assignments. -/
theorem one_exact_circuit_count {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf))) :
    let levels := Nat.log 2 outer + 1
    decode (2 ^ (2 ^ levels)) (exactCount (countWord verify levels)) =
      eventCount (Transcript outer) (fun a => eventCount (Transcript leaf)
        (fun w => verify.eval (Fin.addCases a w) = true) % 2 = 1) := by
  dsimp only
  rw [exact_count_circuit, recover_count_with_boolean_witnesses]

end NPOracle.TodaCountLift
