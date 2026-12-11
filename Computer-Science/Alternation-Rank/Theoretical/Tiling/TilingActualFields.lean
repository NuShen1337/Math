import Theoretical.Tiling.TilingActualFieldsModel
import Theoretical.Tiling.TilingFormulaEncoding
import Theoretical.Rank.GlobalRankEncoding

namespace NPOracle.GridTiling.TilingActualFields

open ThresholdEncoding

private theorem table_rows {m n : Nat} (bit : Fin m → Fin n → Bool) :
    encodeTable bit = (List.ofFn fun i => List.ofFn (bit i)).flatten := by
  unfold encodeTable
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  have index : (⟨i.val * n + j.val, by
    have next := Nat.add_lt_add_left j.isLt (i.val * n)
    exact next.trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n i.isLt)⟩ : Fin (m*n)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * n + j.val = j.val + n * i.val
    ac_rfl
  rw [index, Equiv.symm_apply_apply]

private theorem padRows_complete (width : Nat) (rows : List (List Bool))
    (wide : ∀ row ∈ rows, row.length = width) (tail : List Bool) :
    padRows width rows.length (rows.flatten ++ tail) =
      (rows.flatMap (fun row => row ++ [false]) ++ List.replicate width true ++ [false], tail) := by
  induction rows with
  | nil => simp [padRows]
  | cons row rows ih =>
    have widthRow := wide row (by simp)
    simp only [List.length_cons, List.flatten_cons, List.append_assoc, padRows, ← widthRow,
      List.take_left, List.drop_left', List.flatMap_cons] at *
    simpa only [widthRow, List.append_assoc] using congrArg
      (fun result : List Bool × List Bool => (row ++ ([false] ++ result.1), result.2))
      (ih (fun r mr => wide r (List.mem_cons_of_mem _ mr)))

private theorem extend_table {n : Nat} (G : CertificateVerifier.Signs n) (negative : Bool)
    (tail : List Bool) :
    let old := if negative then G.negative else G.positive
    let extended := if negative then (FinalOutput.extendSigns G).negative else (FinalOutput.extendSigns G).positive
    padRows n n (encodeSign old ++ tail) = (encodeSign extended, tail) := by
  let old := if negative then G.negative else G.positive
  let extended := if negative then (FinalOutput.extendSigns G).negative else (FinalOutput.extendSigns G).positive
  let originalRow := fun i : Fin n => List.ofFn fun j : Fin n =>
    if h : j.val < i.val then old i ⟨j.val,h⟩ else false
  let extendedRow := fun i : Fin (n+1) => List.ofFn fun j : Fin (n+1) =>
    if h : j.val < i.val then extended i ⟨j.val,h⟩ else false
  have original : encodeSign old = (List.ofFn originalRow).flatten :=
    table_rows _
  have extendedWord : encodeSign extended = (List.ofFn extendedRow).flatten :=
    table_rows _
  have oldRow (i : Fin n) : extendedRow i.castSucc = originalRow i ++ [false] := by
    unfold extendedRow originalRow
    rw [List.ofFn_succ']
    have edge (j : Fin n) :
        (if h : j.val < i.val then extended i.castSucc ⟨j.val,h⟩ else false) =
          if h : j.val < i.val then old i ⟨j.val,h⟩ else false := by
      cases negative <;> simp [extended, old, FinalOutput.extendSigns]
    simp only [Fin.val_castSucc, Fin.val_last, dite_eq_right (Nat.not_lt.mpr i.isLt.le), List.concat_eq_append]
    simp only [edge]
  have lastRow : extendedRow (Fin.last n) = List.replicate n true ++ [false] := by
    unfold extendedRow
    rw [List.ofFn_succ']
    simp only [Fin.val_last, Fin.val_castSucc, dite_eq_left (Fin.isLt _),
      dite_eq_right (Nat.lt_irrefl _), List.concat_eq_append]
    cases negative <;> simp [extended, FinalOutput.extendSigns, List.ofFn_const]
  have rows : ∀ row ∈ List.ofFn originalRow, row.length = n := by
    intro row member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    simp [originalRow]
  have main := padRows_complete n (List.ofFn originalRow) rows tail
  rw [List.length_ofFn, ← original] at main
  change padRows n n (encodeSign old ++ tail) = (encodeSign extended, tail)
  rw [main, extendedWord, List.ofFn_succ']
  simp only [List.concat_eq_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    oldRow, lastRow, List.ofFn_eq_map, List.flatMap_def, List.map_map, Function.comp_def, List.append_assoc]

theorem signs_encode {n : Nat} (G : CertificateVerifier.Signs n) :
    signs n (encodeSigns G) = encodeSigns (FinalOutput.extendSigns G) := by
  unfold signs encodeSigns
  rw [show padRows n n (encodeSign G.positive ++ encodeSign G.negative) =
    (encodeSign (FinalOutput.extendSigns G).positive, encodeSign G.negative) from extend_table G false _]
  simpa only [List.append_nil] using congrArg
    (fun r : List Bool × List Bool => encodeSign (FinalOutput.extendSigns G).positive ++ r.1)
    (show padRows n n (encodeSign G.negative ++ []) =
      (encodeSign (FinalOutput.extendSigns G).negative, []) from extend_table G true [])

private theorem local_fields {n : Nat} (I : ThresholdEncoding.Instance) (h : I.queries = n) :
    ActualRankEncoding.encodeFields (fun i =>
      ActualRankEncoding.encodeCircuit ((ActualRankEncoding.ofLastBit I).localCircuit i)) =
        GlobalRankEncoding.trueFields 0 n ++ ActualRankEncoding.encodeCircuit (BooleanCircuit.ofFormula I.formula) := by
  subst n
  simp only [ActualRankEncoding.encodeFields, ActualRankEncoding.ofLastBit, List.finRange_succ_last,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map,
    List.append_nil, Fin.lastCases_castSucc, Fin.lastCases_last, GlobalRankEncoding.trueFields,
    Nat.zero_add, GlobalRankEncoding.trueField_code]

theorem packed_exact {w d : Nat} (T : Instance w d) :
    packed (queryCount w d) (TilingSignWord.planes (TilingSignWord.roles w d))
      (TilingFormulaEncoding.formula T) (encodeNat (2*(T.side*T.side))) =
        encodeActualTiling T := by
  unfold packed encodeActualTiling ActualRankEncoding.encodeInstance
  rw [local_fields _ rfl]
  simp only [ActualRankEncoding.ofLastBit, thresholdInstance, TilingSignWord.planes_encode, signs_encode,
    formula_circuit_code, TilingFormulaEncoding.encode_output, List.append_assoc]
  have projection : ActualRankEncoding.encodeCircuit (BooleanCircuit.projection (Fin.last (queryCount w d))) =
      unary 0 ++ unary (queryCount w d) := by simp [ActualRankEncoding.encodeCircuit, BooleanCircuit.projection,
        ActualRankEncoding.encodeFields]
  rw [projection, List.append_assoc]

end NPOracle.GridTiling.TilingActualFields
