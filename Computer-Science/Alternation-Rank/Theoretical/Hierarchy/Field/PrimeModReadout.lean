import Theoretical.Hierarchy.Field.PrimeModReadoutModel
import Theoretical.Hierarchy.FixedMod.FixedModCounting
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace NPOracle.PrimeModReadout

private theorem cast_mod_zero {p : Nat} (count : Nat) : (count : ZMod p) = 0 ↔ count % p = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- Fermat's theorem plus a single dummy branch gives one of two
multiplicities whose residue is the truth value of the guessed reply. -/
theorem weight_residue {p : Nat} [Fact p.Prime] (count : Nat) (guess : Bool) :
    (weight p count guess : ZMod p) = if guess = expectedBit p count then 1 else 0 := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  have hcoef : ((p - 1 : Nat) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ZMod.natCast_self, zero_sub]
  by_cases hzero : count % p = 0
  · have hz := (cast_mod_zero count).mpr hzero
    cases guess <;> simp [weight, expectedBit, hzero, hz, show p - 1 ≠ 0 by omega]
  · have hn : (count : ZMod p) ≠ 0 := fun he => hzero ((cast_mod_zero count).mp he)
    have hpow := ZMod.pow_card_sub_one_eq_one hn
    cases guess <;> simp [weight, expectedBit, hzero, hcoef, hpow]

/-- The Boolean postprocessor becomes one modular test. This proof makes
no access to the numerical counts in the Boolean verifier. -/
theorem aggregate_readout {p q : Nat} [Fact p.Prime] (counts : Fin q → Nat) (out : Transcript q → Bool) :
    expectedBit p (aggregate p counts out) = out (fun i => expectedBit p (counts i)) := by
  classical
  let actual (i : Fin q) := expectedBit p (counts i)
  have weightProduct (guess : Transcript q) : (∏ i, (weight p (counts i) (guess i) : ZMod p)) =
      if guess = actual then 1 else 0 := by
    simp only [weight_residue]
    by_cases he : guess = actual
    · subst guess
      simp [actual]
    · have hd : ∃ i, guess i ≠ actual i := by by_contra! h; exact he (funext h)
      obtain ⟨i, hi⟩ := hd
      have zero : (∏ j, if guess j = expectedBit p (counts j) then (1 : ZMod p) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp only [zero, ite_eq_right he]
  have actual_count : (aggregate p counts out : ZMod p) = if out actual then 1 else 0 := by
    simp only [aggregate, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_prod, weightProduct]
    calc
      _ = ∑ guess : Transcript q, if guess = actual then (if out actual then (1 : ZMod p) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hg : g = actual
        · subst g
          simp
        · simp [hg]
      _ = _ := by simp
  apply Bool.eq_iff_iff.mpr
  rw [expectedBit, bne_iff_ne, ne_eq, not_congr (cast_mod_zero (p := p) (aggregate p counts out)).symm, actual_count]
  cases out actual <;> simp

private theorem count_indicator {A : Type} [Fintype A] (P : A → Prop) :
    (∑ a : A, indicator (P a) (1 : Nat)) = eventCount A P := by
  classical
  unfold indicator eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem every_copy_count {W : Type} [Fintype W] (verify : W → Bool) (d : Nat) :
    eventCount (Fin d → W) (fun w => (List.ofFn w).all verify = true) = (eventCount W (fun w => verify w = true)) ^ d := by
  let e : {w : Fin d → W // (List.ofFn w).all verify = true} ≃ (Fin d → {a : W // verify a = true}) :=
    { toFun := fun w i => ⟨w.val i, List.all_eq_true.mp w.property _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
      invFun := fun f => ⟨fun i => (f i).val, List.all_eq_true.mpr (by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin]

private theorem tagged_count {W : Type} [Fintype W] {d : Nat} (verify : W → Bool) (guess : Bool) (hd : 0 < d) :
    eventCount (Fin d × (Fin d → W))
      (fun w => ((!guess || decide (w.1.val = 0)) && (List.ofFn w.2).all verify) = true) =
      (if guess then 1 else d) * eventCount (Fin d → W) (fun w => (List.ofFn w).all verify = true) := by
  cases guess
  · simpa only [Bool.not_false, Bool.true_or, Bool.true_and, Bool.false_eq_true, ite_false, FixedModCounting.scaledVerifier] using
      FixedModCounting.scaled_witness_count d (fun w : Fin d → W => (List.ofFn w).all verify)
  · let f : {w : Fin d × (Fin d → W) // ((!true || decide (w.1.val = 0)) && (List.ofFn w.2).all verify) = true} ≃
        {w : Fin d → W // (List.ofFn w).all verify = true} :=
      { toFun := fun w => ⟨w.val.2, (Bool.and_eq_true_iff.mp w.property).2⟩
        invFun := fun w => ⟨(⟨0, hd⟩, w.val), by simpa using w.property⟩
        left_inv := fun w => Subtype.ext (Prod.ext (Fin.ext (of_decide_eq_true (Bool.and_eq_true_iff.mp w.property).1).symm) rfl)
        right_inv := fun _ => rfl }
    rw [eventCount_card, eventCount_card, Nat.card_congr f]
    simp

private theorem block_count {p : Nat} (hp : 1 < p) {W : Type} [Fintype W] (verify : W → Bool) (guess : Bool) :
    eventCount (Block p W) (fun w => blockVerify verify guess w = true) = weight p (eventCount W (fun w => verify w = true)) guess := by
  rw [← count_indicator, Fintype.sum_sum_type]
  have h : (∑ z : Unit, indicator (blockVerify verify guess (Sum.inl z : Block p W) = true) (1 : Nat)) = if guess then 0 else 1 := by
    cases guess <;> simp [blockVerify, indicator]
  have tagged : (∑ z : Fin (p - 1) × (Fin (p - 1) → W), indicator (blockVerify verify guess (Sum.inr z) = true) (1 : Nat)) =
      (if guess then 1 else p - 1) * eventCount W (fun w => verify w = true) ^ (p - 1) := by
    rw [count_indicator]
    change eventCount (Fin (p - 1) × (Fin (p - 1) → W))
      (fun w => ((!guess || decide (w.1.val = 0)) && (List.ofFn w.2).all verify) = true) = _
    rw [tagged_count verify guess (by omega : 0 < p - 1), every_copy_count]
  rw [h, tagged]
  cases guess <;> simp [weight]

private theorem flat_blocks_count {p q : Nat} (hp : 1 < p) {W : Type} [Fintype W]
    (verify : Fin q → W → Bool) (guesses : Transcript q) :
    eventCount (Fin q → Block p W) (fun w => (List.ofFn fun i => blockVerify (verify i) (guesses i) (w i)).all id = true) =
      ∏ i, weight p (eventCount W (fun w => verify i w = true)) (guesses i) := by
  let P (i : Fin q) (w : Block p W) := blockVerify (verify i) (guesses i) w = true
  have h (w : Fin q → Block p W) : (List.ofFn fun i => blockVerify (verify i) (guesses i) (w i)).all id = true ↔ ∀ i, P i (w i) := by
    simp only [List.all_eq_true, List.forall_mem_ofFn_iff, id_eq, P]
  let e : {all : Fin q → Block p W // (List.ofFn fun i => blockVerify (verify i) (guesses i) (all i)).all id = true} ≃
      ((i : Fin q) → {w // P i w}) :=
    { toFun := fun w i => ⟨w.val i, h w.val |>.mp w.property i⟩
      invFun := fun data => ⟨fun i => (data i).val, (h _).mpr fun i => (data i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← eventCount_card]
  exact block_count hp (verify i) (guesses i)

/-- A modular Boolean readout uses a single actual counting predicate
with positive witnesses. Every wrong guessed reply has a block count
divisible by `p`, even when the original nonzero residue is not `1`. -/
theorem flat_prime_readout {p q : Nat} [Fact p.Prime] {W : Type} [Fintype W]
    (verify : Fin q → W → Bool) (out : Transcript q → Bool) :
    FixedModCounting.nonzeroMod p (flatVerify verify out : (Transcript q × (Fin q → Block p W)) → Bool) =
      out (fun i => FixedModCounting.nonzeroMod p (verify i)) := by
  classical
  have count : eventCount (Transcript q × (Fin q → Block p W)) (fun w => flatVerify verify out w = true) =
      aggregate p (fun i => eventCount W (fun w => verify i w = true)) out := by
    rw [← count_indicator, Fintype.sum_prod_type]
    unfold aggregate
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : out g = true
    · simp only [flatVerify, hg, Bool.true_and, ite_true, count_indicator, flat_blocks_count (Fact.out (p := p.Prime)).one_lt]
    · simp [flatVerify, hg, indicator]
  rw [FixedModCounting.nonzeroMod, count]
  apply aggregate_readout

end NPOracle.PrimeModReadout
