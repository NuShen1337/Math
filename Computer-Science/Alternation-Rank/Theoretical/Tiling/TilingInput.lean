import Theoretical.Tiling.TilingInputModel
import Theoretical.Tiling.TilingEncoding
import Theoretical.Rank.ActualRankEncoding
import Theoretical.Rank.GlobalRankEncoding

namespace NPOracle.GridTiling

open ThresholdEncoding

theorem readTilingInput_encode (I : TilingInput) : readTilingInput (encodeTilingInput I) = some I := by
  cases I with
  | mk d side corner horizontal vertical =>
    let rows := encodeTable horizontal ++ (encodeTable vertical ++ encodeNat side)
    have hcut : corner.val < d ∧ 2 * (d * d) ≤ rows.length :=
      ⟨corner.isLt, by simp [rows, Nat.two_mul]⟩
    have hh : readTable rows = horizontal := by
      funext i j
      exact readTable_encode horizontal i j _
    have hv : readTable (rows.drop (d * d)) = vertical := by
      unfold rows
      rw [List.drop_left' (encodeTable_length horizontal)]
      funext i j
      exact readTable_encode vertical i j _
    have hs : rows.drop (2 * (d * d)) = encodeNat side := by
      unfold rows
      rw [← List.append_assoc, List.drop_left' (by simp [Nat.two_mul] :
        (encodeTable horizontal ++ encodeTable vertical).length = 2 * (d * d))]
    simp only [encodeTilingInput, readTilingInput, List.append_assoc, readUnary_encode, bind, Option.bind_some]
    change (if h : corner.val < d ∧ 2 * (d * d) ≤ rows.length then some _ else none) = _
    rw [dite_eq_left hcut, hh, hv, hs, readNat_encode]

private theorem readTilingInput_dimensions {bits : List Bool} {I : TilingInput}
    (h : readTilingInput bits = some I) : I.side.size ≤ bits.length ∧ I.tiles ≤ bits.length := by
  cases hd : readUnary bits with
  | none => simp [readTilingInput, hd] at h
  | some pair =>
    obtain ⟨d, rest⟩ := pair
    have hlen := readUnary_length hd
    cases hc : readUnary rest with
    | none => simp [readTilingInput, hd, hc] at h
    | some pair =>
      obtain ⟨corner, rows⟩ := pair
      have hrows := readUnary_length hc
      by_cases hcut : corner < d ∧ 2 * (d * d) ≤ rows.length
      · simp only [readTilingInput, hd, hc, bind, Option.bind_some, dite_eq_left hcut, Option.some.injEq] at h
        subst I
        let tail := rows.drop (2 * (d * d))
        have htail : tail.length ≤ rows.length := by simp [tail, List.length_drop]
        have hside : (readNat tail).size ≤ tail.length := Nat.size_le.mpr (binary_bound tail.get)
        change (readNat tail).size ≤ bits.length ∧ d ≤ bits.length
        omega
      · simp [readTilingInput, hd, hc, hcut] at h

private theorem encodedBound_mono {w₁ w₂ d₁ d₂ : Nat} (hw : w₁ ≤ w₂) (hd : d₁ ≤ d₂) :
    encodedTilingSizeBound w₁ d₁ ≤ encodedTilingSizeBound w₂ d₂ := by
  have hq : queryCount w₁ d₁ ≤ queryCount w₂ d₂ := by
    rw [query_count, query_count]
    have hsq := Nat.pow_le_pow_left hd 2
    omega
  have hcomp : Shallow.comparisonSizeBound w₁ ≤ Shallow.comparisonSizeBound w₂ := by
    unfold Shallow.comparisonSizeBound
    exact Nat.add_le_add_left (Nat.mul_le_mul hw (by omega)) _
  have hfield : Shallow.fieldSizeBound w₁ ≤ Shallow.fieldSizeBound w₂ := by
    unfold Shallow.fieldSizeBound
    omega
  have hformula : Shallow.outputSizeBound w₁ d₁ ≤ Shallow.outputSizeBound w₂ d₂ := by
    have hmul := Nat.mul_le_mul hq (show 7 + 2 * Shallow.fieldSizeBound w₁ ≤ 7 + 2 * Shallow.fieldSizeBound w₂ by omega)
    unfold Shallow.outputSizeBound
    exact Nat.add_le_add_left (Nat.mul_le_mul hd (by omega)) _
  have hsq := Nat.mul_le_mul hq hq
  have hmul := Nat.mul_le_mul (Nat.add_le_add_left hq 5) hformula
  dsimp only [encodedTilingSizeBound]
  omega

/-- Both modes are reductions on all bit strings, including malformed tiling
inputs. The bound uses only the source bit length in both width parameters. -/
theorem reduceTiling_correct (lastBit : Bool) (bits : List Bool) :
    (Language (reduceTiling lastBit bits) ↔ TilingLanguage bits) ∧
    (reduceTiling lastBit bits).length ≤ encodedTilingSizeBound bits.length bits.length := by
  cases h : readTilingInput bits with
  | none => simp [reduceTiling, TilingLanguage, Language, readInstance, h]
  | some I =>
    have ⟨hw, hd⟩ := readTilingInput_dimensions h
    constructor
    · simp only [reduceTiling, h, encodedTiling_correct]
      constructor
      · exact fun hf => ⟨I, h, hf⟩
      · rintro ⟨J, hJ, hJt⟩
        rw [h, Option.some.injEq] at hJ
        exact hJ.symm ▸ hJt
    · have hl : (encodedTiling I.grid lastBit).length ≤ encodedTilingSizeBound I.side.size I.tiles :=
        encodedTiling_length I.grid lastBit
      simpa only [reduceTiling, h] using hl.trans (encodedBound_mono hw hd)

private theorem encodeActualTiling_correct {w d : Nat} (T : Instance w d) :
    ActualRankEncoding.Language (encodeActualTiling T) ↔ FullTiling T := by
  rw [encodeActualTiling, ActualRankEncoding.encoded_iff, ActualRankEncoding.ofLastBit_correct _ rfl]
  exact (Shallow.output_rank_thresholds T).2

private theorem encodeActualTiling_length {w d : Nat} (T : Instance w d) :
    (encodeActualTiling T).length ≤ 6 * encodedTilingSizeBound w d := by
  let q := queryCount w d
  have h := ActualRankEncoding.ofLastBit_length (thresholdInstance T true)
  change (encodeActualTiling T).length ≤ ActualRankEncoding.lastBitEncodingBound q
    (Shallow.outputFormula T).size (2 * (T.side * T.side)).size at h
  have hsize := Nat.mul_le_mul_left (5 + q) (Shallow.output_bounds T).1
  have hbits := Nat.size_le.mpr (tilingThreshold_fits T)
  have hq : q ≤ q * q := by
    by_cases hz : q = 0
    · simp [hz]
    · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
  have hs : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
  have ht : q * (q + 6) = q * q + 6 * q := by ring
  unfold ActualRankEncoding.lastBitEncodingBound at h
  rw [hs, ht] at h
  change _ ≤ 6 * (q + 2 + 2 * (q * q) + (5 + q) * Shallow.outputSizeBound w d + (w + w + 2))
  omega

/-- The tiling gadget has a polynomial-length reduction into the language
with arbitrary local gate tables and an arbitrary output circuit. -/
theorem reduceTilingActual_correct (bits : List Bool) :
    (ActualRankEncoding.Language (reduceTilingActual bits) ↔ TilingLanguage bits) ∧
    (reduceTilingActual bits).length ≤ 6 * encodedTilingSizeBound bits.length bits.length := by
  cases h : readTilingInput bits with
  | none =>
    simp [reduceTilingActual, TilingLanguage, ActualRankEncoding.Language, ActualRankEncoding.readInstance,
      readUnary, h]
  | some I =>
    have ⟨hw, hd⟩ := readTilingInput_dimensions h
    constructor
    · simp only [reduceTilingActual, h, encodeActualTiling_correct]
      constructor
      · exact fun hf => ⟨I, h, hf⟩
      · rintro ⟨J, hJ, hJt⟩
        rw [h, Option.some.injEq] at hJ
        exact hJ.symm ▸ hJt
    · have hm := Nat.mul_le_mul_left 6 (encodedBound_mono hw hd)
      simpa only [reduceTilingActual, h] using (encodeActualTiling_length I.grid).trans hm

theorem encodeGlobalTiling_correct {w d : Nat} (T : Instance w d) :
    GlobalRankEncoding.Language (encodeGlobalTiling T) ↔ FullTiling T := by
  unfold GlobalRankEncoding.Language encodeGlobalTiling
  rw [GlobalRankEncoding.readInstance_encode]
  simp only [Option.some.injEq, exists_eq_left']
  simp only [GlobalRankEncoding.Accepts, globalTilingInstance]
  have out : (BooleanCircuit.ofFormula (Shallow.outputFormula T)).eval =
      fun v => (Shallow.outputFormula T).eval v := funext (BooleanCircuit.eval_ofFormula _)
  rw [out]
  exact (Shallow.output_rank_thresholds T).1

theorem formula_circuit_code {n : Nat} (p : UnboundedFormula (Fin n)) :
    ActualRankEncoding.encodeCircuit (BooleanCircuit.ofFormula p) = unary 1 ++ unary n ++ encodeFormula p := by
  unfold ActualRankEncoding.encodeCircuit BooleanCircuit.ofFormula ActualRankEncoding.encodeFields
  change unary 1 ++ unary n ++ (List.finRange 1).flatMap
    (fun i => encodeFormula (Fin.eq_zero i ▸ p : UnboundedFormula (Fin (n + i.val)))) = _
  rw [show List.finRange 1 = [0] by rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem encodeGlobalTiling_length {w d : Nat} (T : Instance w d) :
    (encodeGlobalTiling T).length ≤ 2 * encodedTilingSizeBound w d := by
  have base := encodedTiling_length T false
  have len : (encodeGlobalTiling T).length = (encodedTiling T false).length + queryCount w d + 2 := by
    simp only [encodeGlobalTiling, GlobalRankEncoding.encodeInstance, globalTilingInstance,
      formula_circuit_code, encodedTiling, encodeInstance, thresholdInstance,
      List.length_cons, List.length_append, unary_length]
    omega
  rw [len]
  dsimp only [encodedTilingSizeBound] at *
  omega

/-- The four-matching reduction targets the general `ALT_bin` wire format. -/
theorem reduceTilingGlobal_correct (bits : List Bool) :
    (GlobalRankEncoding.Language (reduceTilingGlobal bits) ↔ TilingLanguage bits) ∧
    (reduceTilingGlobal bits).length ≤ 2 * encodedTilingSizeBound bits.length bits.length := by
  cases h : readTilingInput bits with
  | none =>
    simp [reduceTilingGlobal, h, TilingLanguage, GlobalRankEncoding.Language,
      GlobalRankEncoding.readInstance, RankHeaderTM.readHeader, readUnary]
  | some I =>
    have ⟨hw, hd⟩ := readTilingInput_dimensions h
    constructor
    · simp [reduceTilingGlobal, h, encodeGlobalTiling_correct, TilingLanguage]
    · have bound := Nat.mul_le_mul_left 2 (encodedBound_mono hw hd)
      simpa only [reduceTilingGlobal, h] using (encodeGlobalTiling_length I.grid).trans bound

theorem global_output_length_polynomial (bits : List Bool) :
    (reduceTilingGlobal bits).length ≤ 2500 * (bits.length + 1) ^ 7 := by
  refine (reduceTilingGlobal_correct bits).2.trans ?_
  simp only [encodedTilingSizeBound, Shallow.outputSizeBound, Shallow.fieldSizeBound,
    Shallow.comparisonSizeBound, query_count]
  ring_nf
  omega

end NPOracle.GridTiling
