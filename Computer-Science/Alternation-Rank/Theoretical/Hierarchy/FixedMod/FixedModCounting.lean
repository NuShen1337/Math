import Theoretical.Hierarchy.FixedMod.FixedModCountingModel
import Theoretical.Witness.WitnessProbability
import Mathlib.Data.Finset.Sort

namespace NPOracle.FixedModCounting

theorem scaled_witness_count {Witness : Type} [Fintype Witness] (copies : Nat) (verify : Witness → Bool) :
    eventCount (Fin copies × Witness) (fun w => scaledVerifier copies verify w = true) =
      copies * eventCount Witness (fun w => verify w = true) := by
  let e : {w : Fin copies × Witness // scaledVerifier copies verify w = true} ≃ Fin copies × {w : Witness // verify w = true} :=
    { toFun := fun w => (w.val.1, ⟨w.val.2, w.property⟩)
      invFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_prod, Nat.card_fin]

private theorem scaled_zero_iff {q p : Nat} (hq : 0 < q) (hp : 0 < p) (divides : p ∣ q) (m : Nat) :
    ((q / p) * m) % q = 0 ↔ m % p = 0 := by
  let d := q / p
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hq divides) hp
  have hq' : q = d * p := (Nat.div_mul_cancel divides).symm
  change (d * m) % q = 0 ↔ _
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
  rw [hq']
  exact Nat.mul_dvd_mul_iff_left hd

/-- The multiplicity reduction works for every positive divisor `p` of
the target modulus `q`, and therefore for any fixed prime factor. -/
theorem smaller_modulus_from_divisor {Witness : Type} [Fintype Witness] {q p : Nat} (hq : 0 < q) (hp : 0 < p)
    (divides : p ∣ q) (verify : Witness → Bool) :
    nonzeroMod q (scaledVerifier (q / p) verify) = nonzeroMod p verify := by
  rw [nonzeroMod, nonzeroMod, scaled_witness_count]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq]
  exact not_congr (scaled_zero_iff hq hp divides _)

private theorem dummy_count {q : Nat} (r : Fin q) : eventCount (Fin q) (fun i => i.val < offset q r) = offset q r := by
  have hq : 0 < q := by have := r.isLt; omega
  let b := offset q r
  have hb : b ≤ q := (Nat.mod_lt _ hq).le
  let e : {i : Fin q // i.val < b} ≃ Fin b :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨i.castLE hb, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_fin]

theorem shifted_witness_count {Witness : Type} [Fintype Witness] {q : Nat} (verify : Witness → Bool) (r : Fin q) :
    eventCount (Witness ⊕ Fin q) (fun w => shiftedVerifier verify r w = true) =
      eventCount Witness (fun w => verify w = true) + offset q r := by
  let P (w : Witness) := verify w = true
  let Q (i : Fin q) := i.val < offset q r
  let e : {w : Witness ⊕ Fin q // shiftedVerifier verify r w = true} ≃ {w // P w} ⊕ {i // Q i} :=
    { toFun := fun w => match w with
      | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
      | ⟨.inr i, hi⟩ => .inr ⟨i, of_decide_eq_true hi⟩
      invFun := fun
        | .inl x => ⟨.inl x.val, x.property⟩
        | .inr i => ⟨.inr i.val, decide_eq_true i.property⟩
      left_inv := by rintro ⟨w, hw⟩; cases w <;> rfl
      right_inv := fun w => by cases w <;> rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_sum]
  change Nat.card {w // P w} + Nat.card {i // Q i} = _
  rw [← eventCount_card, ← eventCount_card, dummy_count]

private theorem shifted_zero_iff {q : Nat} (m : Nat) (r : Fin q) : (m + offset q r) % q = 0 ↔ m % q = r.val := by
  have hq : 0 < q := by have := r.isLt; omega
  have hm := Nat.mod_lt m hq
  by_cases hr : r.val = 0
  · simp only [offset, hr, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
  · have hOffset : offset q r = q - r.val := Nat.mod_eq_of_lt (by have := r.isLt; omega)
    rw [hOffset, Nat.add_mod, Nat.mod_eq_of_lt (by have := r.isLt; omega : q - r.val < q)]
    by_cases hi : m % q + (q - r.val) < q
    · rw [Nat.mod_eq_of_lt hi]
      have := r.isLt
      omega
    · have hge : q ≤ m % q + (q - r.val) := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : m % q + (q - r.val) - q < q)]
      have := r.isLt
      omega

theorem shifted_modulus_test {Witness : Type} [Fintype Witness] {q : Nat} (verify : Witness → Bool) (r : Fin q) :
    nonzeroMod q (shiftedVerifier verify r) = false ↔
      eventCount Witness (fun w => verify w = true) % q = r.val := by
  rw [nonzeroMod, shifted_witness_count]
  simp only [bne_eq_false_iff_eq, shifted_zero_iff]

/-- All offsets are fixed before receiving an answer. Exactly one shifted
test is zero, and its index is the residue of the original count. -/
theorem decode_all_residues {Witness : Type} [Fintype Witness] {q : Nat} (hq : 0 < q) (verify : Witness → Bool) :
    readResidue (fun r => nonzeroMod q (shiftedVerifier verify r)) =
      some ⟨eventCount Witness (fun w => verify w = true) % q, Nat.mod_lt _ hq⟩ := by
  let r : Fin q := ⟨eventCount Witness (fun w => verify w = true) % q, Nat.mod_lt _ hq⟩
  let test (i : Fin q) := !nonzeroMod q (shiftedVerifier verify i)
  have he (i : Fin q) : test i = true ↔ i = r := by
    have hb (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
    change (!nonzeroMod q (shiftedVerifier verify i)) = true ↔ i = r
    rw [hb, shifted_modulus_test]
    exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
  change (List.finRange q).find? test = some r
  cases hx : (List.finRange q).find? test with
  | none =>
    have impossible := (List.find?_eq_none.mp hx) r (List.mem_finRange r)
    simp [(he r).mpr rfl] at impossible
  | some i =>
    have h := List.find?_some hx
    rw [(he i).mp h]

end NPOracle.FixedModCounting
