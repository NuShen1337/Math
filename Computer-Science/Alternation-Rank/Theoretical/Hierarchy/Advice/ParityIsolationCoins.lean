import Theoretical.Hierarchy.Advice.ParityIsolationCoinsModel
import Theoretical.Hierarchy.Advice.ParityIsolationBatch
import Mathlib.Data.Fintype.Sigma

namespace NPOracle.ParityIsolation

private theorem bit_round_trip (b : Bool) : boolBit (fieldBit b) = b := by cases b <;> decide

private theorem field_round_trip (v : ZMod 2) : fieldBit (boolBit v) = v := by
  have each (i : Fin 2) : fieldBit (boolBit ((ZMod.finEquiv 2) i)) = (ZMod.finEquiv 2) i := by
    fin_cases i <;> decide
  simpa only [RingEquiv.apply_symm_apply] using each ((ZMod.finEquiv 2).symm v)

def fairCoinEquiv (n : Nat) : (Coin n → Bool) ≃ BatchTape n where
  toFun := decodeCoinTape
  invFun := encodeCoinTape
  left_inv bits := by
    funext i
    rcases i with ⟨j, ⟨k, row, bit⟩⟩
    cases bit <;> simp only [encodeCoinTape, decodeCoinTape, bit_round_trip]
  right_inv tape := by
    funext j k row
    apply Prod.ext
    · funext i
      simp only [encodeCoinTape, decodeCoinTape, field_round_trip]
    · simp only [encodeCoinTape, decodeCoinTape, field_round_trip]

theorem isolation_fair_coin_bound (n : Nat) :
    Fintype.card (Coin n) ≤ 9 * (n + 3) * (n + 2) * (n + 1) := by
  have h (k : Fin (n + 3)) : k.val * (n + 1) ≤ (n + 2) * (n + 1) :=
    Nat.mul_le_mul_right _ (by have := k.isLt; omega)
  simp only [Coin, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, Fintype.card_sum,
    Fintype.card_unit]
  calc
    9 * ∑ k : Fin (n + 3), k.val * (n + 1) ≤ 9 * ∑ _ : Fin (n + 3), (n + 2) * (n + 1) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun k _ => h k)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change 9 * ((n + 3) * ((n + 2) * (n + 1))) = _
      ac_rfl

/-- The counting bound applies directly to unbiased Boolean coins, with one
coin for each actual hash coefficient and offset. -/
theorem randomized_fair_raw_batch_isolation {n : Nat} (circuit : BooleanCircuit n) :
    ((∃ x : Transcript n, circuit.eval x = true) →
      3 * eventCount (Coin n → Bool) (fun coins => batchOutput circuit BinaryResidue.wordCircuitParity (decodeCoinTape coins) = false) ≤
        2 ^ Fintype.card (Coin n)) ∧
    ((∀ x : Transcript n, circuit.eval x = false) → ∀ coins : Coin n → Bool,
      batchOutput circuit BinaryResidue.wordCircuitParity (decodeCoinTape coins) = false) := by
  obtain ⟨yes, no⟩ := randomized_raw_batch_isolation circuit
  refine ⟨fun hs => ?_, fun hn coins => no hn (decodeCoinTape coins)⟩
  let e := fairCoinEquiv n
  let P (t : BatchTape n) := batchOutput circuit BinaryResidue.wordCircuitParity t = false
  let f : {coins : Coin n → Bool // P (decodeCoinTape coins)} ≃ {t : BatchTape n // P t} :=
    { toFun := fun coins => ⟨e coins.val, coins.property⟩
      invFun := fun t => ⟨e.symm t.val, by
        change P (e (e.symm t.val))
        rw [e.apply_symm_apply]
        exact t.property⟩
      left_inv := fun t => Subtype.ext (e.symm_apply_apply t.val)
      right_inv := fun t => Subtype.ext (e.apply_symm_apply t.val) }
  have hevent : eventCount (Coin n → Bool) (fun coins => P (decodeCoinTape coins)) = eventCount (BatchTape n) P := by
    rw [eventCount_card, eventCount_card, Nat.card_congr f]
  have hcard : Fintype.card (BatchTape n) = 2 ^ Fintype.card (Coin n) := by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  change 3 * eventCount (Coin n → Bool) (fun coins => P (decodeCoinTape coins)) ≤ _
  rw [hevent, ← hcard]
  exact yes hs

end NPOracle.ParityIsolation
