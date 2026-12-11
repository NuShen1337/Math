import Theoretical.Tiling.TilingLegalTM
import Theoretical.Tiling.TilingSideTM

namespace NPOracle.GridTiling.TilingLegalTM

open Turing StateTransition ThresholdEncoding

/-- The side stage keeps the side word little-endian and the predecessor
word big-endian. The constant word for one has the same width as both. -/
def arithmeticWords (input : List Bool) : Bound → List Bool
  | .side => ((TilingSideTM.final input).stk .side).reverse
  | .previous => (TilingSideTM.final input).stk .predecessor
  | .one =>
    match (readNat input).size with
    | 0 => []
    | n + 1 => List.replicate n false ++ [true]

theorem arithmeticWords_width (raw : List Bool) (k : Bound) :
    (arithmeticWords raw k).length = (readNat raw).size := by
  cases k with
  | side => simp [arithmeticWords, TilingSideTM.final, TilingSideTM.config]
  | previous => exact (TilingSideTM.predecessorWord_spec raw).2
  | one =>
    unfold arithmeticWords
    cases (readNat raw).size <;> simp

theorem arithmeticWords_side (raw : List Bool) : readNat (arithmeticWords raw .side) = readNat raw := by
  simp [arithmeticWords, TilingSideTM.final, TilingSideTM.config, readNat_encode]

theorem arithmeticWords_previous (raw : List Bool) : readNat (arithmeticWords raw .previous) = readNat raw - 1 :=
  (TilingSideTM.predecessorWord_spec raw).1

theorem arithmeticWords_one (raw : List Bool) (h : 0 < (readNat raw).size) :
    readNat (arithmeticWords raw .one) = 1 := by
  unfold arithmeticWords
  cases hw : (readNat raw).size with
  | zero => omega
  | succ n =>
    simp only [BinaryWord.readNat_skip_zeroes]
    rfl

/-- Specialize the legal-formula controller to the source format. Its two
variable bounds are the words produced by the verified side arithmetic. -/
theorem run_after_side (I : TilingInput) (tile : Fin I.tiles) (raw : List Bool) (h : readNat raw = I.side) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start I.side.size (arithmeticWords raw) (tile == I.corner)) (some c)
        (2000 * (raw.length + 1)^3)) ∧ machine.step c = none ∧
      c.stk (.inl .output) = TilingFormulaEncoding.legal I.grid tile ∧
      (∀ k, c.stk (.inl (.word k)) = arithmeticWords raw k) := by
  have width (k : Bound) : (arithmeticWords raw k).length = I.side.size := by
    rw [arithmeticWords_width, h]
  have side : readNat (arithmeticWords raw .side) = I.grid.side := by
    rw [arithmeticWords_side, h]
    rfl
  have previous : readNat (arithmeticWords raw .previous) = I.grid.side - 1 := by
    rw [arithmeticWords_previous, h]
    rfl
  have oneWord (positive : 0 < I.side.size) : readNat (arithmeticWords raw .one) = 1 :=
    arithmeticWords_one raw (by rwa [h])
  obtain ⟨c, ⟨run⟩, halt, out, preserved⟩ := run_encoded_legal I.grid tile _ width side previous oneWord
  have len := BinaryWord.trim_length raw
  rw [BinaryWord.trim_eq_encode, encodeNat_length, h] at len
  have clock : timeBound I.side.size ≤ 2000 * (raw.length + 1)^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact ⟨c, ⟨⟨run.toEvalsTo, run.steps_le_m.trans clock⟩⟩, halt, out, preserved⟩

end NPOracle.GridTiling.TilingLegalTM
