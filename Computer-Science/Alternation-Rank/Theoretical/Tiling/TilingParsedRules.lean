import Theoretical.Tiling.TilingInputTM
import Theoretical.Rank.RankHeaderTM

namespace NPOracle.GridTiling

open StateTransition ThresholdEncoding

private theorem encode_read_prefix (rows columns : Nat) (bits : List Bool) (hlen : rows*columns ≤ bits.length) :
    encodeTable (readTable bits : Fin rows → Fin columns → Bool) = bits.take (rows*columns) := by
  apply List.ext_getElem
  · simp [List.length_take_of_le hlen]
  · intro i h₁ h₂
    have hi : i < rows*columns := by simpa only [encodeTable_length] using h₁
    have hb : i < bits.length := hi.trans_le hlen
    simp only [encodeTable, List.getElem_ofFn, readTable, List.getD_eq_getElem?_getD, List.getElem_take]
    let p : Fin (rows*columns) := ⟨i,hi⟩
    change bits[(finProdFinEquiv (finProdFinEquiv.symm p)).val]?.getD false = bits[i]
    rw [Equiv.apply_symm_apply]
    change bits[i]?.getD false = bits[i]
    rw [List.getElem?_eq_getElem hb]
    rfl

theorem parsed_fields_bounds {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) :
    f.corner < f.tiles ∧ f.rules.length = 2*(f.tiles*f.tiles) ∧ f.tiles ≤ raw.length ∧ f.side.length ≤ raw.length := by
  cases ht : readUnary raw with
  | none => simp [TilingInputTM.read, ht] at parsed
  | some rest =>
    obtain ⟨d, rest⟩ := rest
    cases hc : readUnary rest with
    | none => simp [TilingInputTM.read, ht, hc] at parsed
    | some tail =>
      obtain ⟨c, tail⟩ := tail
      by_cases ok : c < d ∧ 2*(d*d) ≤ tail.length
      · have htlen := readUnary_length ht
        have hclen := readUnary_length hc
        simp [TilingInputTM.read, ht, hc, ok] at parsed
        subst f
        simp only [List.length_take_of_le ok.2, List.length_drop]
        exact ⟨ok.1, True.intro, by omega, by omega⟩
      · simp [TilingInputTM.read, ht, hc, ok] at parsed

theorem parsed_rules_exact {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) :
    ∃ cornerFits : f.corner < f.tiles,
      let d := f.tiles
      let I : TilingInput := ⟨d, readNat f.side, ⟨f.corner, cornerFits⟩,
        readTable f.rules, readTable (f.rules.drop (d*d))⟩
      readTilingInput raw = some I ∧
        encodeTable I.horizontal = f.rules.take (d*d) ∧ encodeTable I.vertical = f.rules.drop (d*d) := by
  obtain ⟨hc, hlen, _, _⟩ := parsed_fields_bounds parsed
  refine ⟨hc, ?_⟩
  dsimp only
  have hneg : (f.rules.drop (f.tiles*f.tiles)).length = f.tiles*f.tiles := by
    rw [List.length_drop, hlen]
    omega
  refine ⟨?_, encode_read_prefix f.tiles f.tiles f.rules (by omega), ?_⟩
  · rw [← TilingInputTM.read_refines, parsed]
    simp [TilingInputTM.Fields.toInput, hc]
  · rw [encode_read_prefix f.tiles f.tiles _ hneg.ge]
    let negative := f.rules.drop (f.tiles*f.tiles)
    change negative.take (f.tiles*f.tiles) = negative
    calc
      negative.take (f.tiles*f.tiles) = negative.take negative.length := congrArg (fun n => negative.take n) hneg.symm
      _ = negative := List.take_length

/-- The split scanner on the parsed rule tape writes the horizontal table and
keeps the vertical table in its original position on the source tape. -/
theorem run_split_parsed_rules {raw : List Bool} {f : TilingInputTM.Fields} (parsed : TilingInputTM.read raw = some f) :
    Nonempty (EvalsToInTime RankHeaderTM.machine.step
      (RankHeaderTM.ready (.row false) {
        source := f.rules
        width := List.replicate f.tiles ()
        positiveRows := List.replicate f.tiles () })
      (some (RankHeaderTM.headerFinal ⟨f.tiles, f.rules.take (f.tiles*f.tiles), f.rules.drop (f.tiles*f.tiles)⟩))
      (f.tiles*(2*f.tiles+3)+f.tiles*f.tiles+3)) := by
  have hlen := (parsed_fields_bounds parsed).2.1
  simpa only [List.take_append_drop] using RankHeaderTM.read_first_square f.tiles
    (f.rules.take (f.tiles*f.tiles)) (f.rules.drop (f.tiles*f.tiles)) (List.length_take_of_le (by omega))

end NPOracle.GridTiling
