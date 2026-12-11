import Theoretical.Hierarchy.Field.PrimeModQuantifierStepModel
import Theoretical.Hierarchy.Field.PrimeModExistential

namespace NPOracle.PrimeModReadout

open FixedModCounting ParityIsolation TodaExistential

theorem negate_mod_result {p : Nat} [Fact p.Prime] {W : Type} [Fintype W] (verify : W → Bool) :
    nonzeroMod p (negate (p := p) verify) = !nonzeroMod p verify :=
  flat_prime_readout (fun _ : Fin 1 => verify) (fun bits => !bits 0)

theorem amplify_mod_result {p outer : Nat} [Fact p.Prime] {Seed W : Type} [Fintype W]
    (verify : Seed → Transcript outer → W → Bool) (tapes : AmplifiedSeed Seed outer) (x : Transcript outer) :
    nonzeroMod p (amplify (p := p) verify tapes x) = majority (fun i => nonzeroMod p (verify (tapes i) x)) :=
  flat_prime_readout _ _

theorem twice_isolate_mod_result {p outer : Nat} [Fact p.Prime] {W : Type} [Fintype W]
    (verify : Transcript outer → W → Bool) (tapes : DoubleTape outer) :
    nonzeroMod p (twiceIsolate (p := p) verify tapes) =
      (nonzeroMod p (modExistentialVerifier (p := p) verify tapes.1) ||
        nonzeroMod p (modExistentialVerifier (p := p) verify tapes.2)) :=
  flat_prime_readout _ _

private theorem width_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem block_card_bound {p bits : Nat} {W : Type} [Fintype W] (h : Fintype.card W ≤ 2 ^ bits) :
    Fintype.card (Block p W) ≤ 2 ^ ((p - 1) * (bits + 1) + 1) := by
  let k := p - 1
  change Fintype.card (Block p W) ≤ 2 ^ (k * (bits + 1) + 1)
  have count : Fintype.card (Block p W) = 1 + k * Fintype.card W ^ k := by
    simp only [Block, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_unit, k]
  have htag : k ≤ 2 ^ k := (Nat.le_succ _).trans (width_pow _)
  have hpow : Fintype.card W ^ k ≤ (2 ^ bits) ^ k := Nat.pow_le_pow_left h _
  calc
    _ = 1 + k * Fintype.card W ^ k := count
    _ ≤ 1 + (2 ^ k) * (2 ^ bits) ^ k := Nat.add_le_add_left (Nat.mul_le_mul htag hpow) _
    _ = 1 + 2 ^ (k * (bits + 1)) := by rw [← pow_mul, ← pow_add]; congr 2; ring
    _ ≤ _ := by rw [pow_succ]; have := Nat.pow_pos (n := k * (bits + 1)) (by decide : 0 < 2); omega

theorem flat_card_bound {p slots bits : Nat} {W : Type} [Fintype W] (h : Fintype.card W ≤ 2 ^ bits) :
    Fintype.card (FlatWitness p slots W) ≤ 2 ^ bitsBound p slots bits := by
  have hb := block_card_bound (p := p) h
  unfold bitsBound
  simp only [FlatWitness, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  calc
    _ ≤ 2 ^ slots * (2 ^ ((p - 1) * (bits + 1) + 1)) ^ slots := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- For fixed prime `p`, the finite witness space of one composed layer
admits a number of bits polynomial in the inner and outer widths. -/
theorem exists_card_bound {p outer bits : Nat} {W : Type} [Fintype W] (h : Fintype.card W ≤ 2 ^ bits) :
    Fintype.card (ExistsWitness p outer W) ≤ 2 ^ existsBitsBound p outer bits := by
  have hinner := flat_card_bound (p := p) (slots := 2 * rounds outer) h
  have ht : Fintype.card (Transcript outer × FlatWitness p (2 * rounds outer) W) ≤
      2 ^ (outer + bitsBound p (2 * rounds outer) bits) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_add]
    exact Nat.mul_le_mul_left _ hinner
  exact flat_card_bound (flat_card_bound ht)

end NPOracle.PrimeModReadout
