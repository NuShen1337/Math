import Theoretical.Hierarchy.Field.PrimeModPrefix
import Theoretical.Hierarchy.Toda.TodaPrefixResources

namespace NPOracle.PrimeModReadout

open FixedModCounting TodaExistential Quantifiers

theorem randomized_fair_mod_prefix (p : Nat) [Fact p.Prime] (qs : Quantifiers) (body : Assignments qs → Bool) :
    3 * eventCount (CoinPosition qs → Bool)
      (fun tape => nonzeroMod p (prefixVerifier p qs body (decodeSeed qs tape)) ≠ trueFor qs body) ≤
        2 ^ Fintype.card (CoinPosition qs) := by
  let e := fairPrefixEquiv qs
  let wrong (tape : Seed qs) := nonzeroMod p (prefixVerifier p qs body tape) ≠ trueFor qs body
  let f : {bits : CoinPosition qs → Bool // wrong (decodeSeed qs bits)} ≃ {tape : Seed qs // wrong tape} :=
    { toFun := fun x => ⟨e x.val, x.property⟩
      invFun := fun y => ⟨e.symm y.val, by change wrong (e (e.symm y.val)); rw [e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  have hc : eventCount (CoinPosition qs → Bool) (fun bits => wrong (decodeSeed qs bits)) = eventCount (Seed qs) wrong := by
    rw [eventCount_card, eventCount_card, Nat.card_congr f]
  have hcard : Fintype.card (Seed qs) = 2 ^ Fintype.card (CoinPosition qs) := by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  change 3 * eventCount (CoinPosition qs → Bool) (fun bits => wrong (decodeSeed qs bits)) ≤ _
  rw [hc, ← hcard]
  exact randomized_mod_prefix p qs body

/-- Every fixed modulus greater than one works. The final verifier is the
prime-divisor verifier with a constant multiplicity factor, on the same
independent Boolean tape. -/
theorem randomized_fixed_mod_prefix (q : Nat) (hq : 2 ≤ q) (qs : Quantifiers) (body : Assignments qs → Bool) :
    ∃ p, p.Prime ∧ p ∣ q ∧
      3 * eventCount (CoinPosition qs → Bool) (fun tape => nonzeroMod q
        (scaledVerifier (q / p) (prefixVerifier p qs body (decodeSeed qs tape))) ≠ trueFor qs body) ≤
          2 ^ Fintype.card (CoinPosition qs) := by
  obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd (n := q) (by omega)
  refine ⟨p, prime, divides, ?_⟩
  simp_rw [smaller_modulus_from_divisor (by omega : 0 < q) prime.pos divides]
  exact @randomized_fair_mod_prefix p ⟨prime⟩ qs body

private noncomputable def boundPoly (p : Nat) (slots bits : Polynomial Nat) : Polynomial Nat :=
  slots * (Polynomial.C (p - 1) * (bits + 1) + 2)

private noncomputable def prefixPoly (p : Nat) : Nat → Polynomial Nat
  | 0 => 0
  | t + 1 =>
    let x : Polynomial Nat := Polynomial.X
    let arity := prefixPoly p t
    let amplified := boundPoly p (16 * (x + 4)) (boundPoly p 1 arity)
    let isolated := boundPoly p (9 * (x + 3)) (x + amplified)
    boundPoly p 1 (boundPoly p 2 isolated)

private theorem eval_bound (p : Nat) (a b : Polynomial Nat) (x : Nat) :
    (boundPoly p a b).eval x = bitsBound p (a.eval x) (b.eval x) := by
  simp only [boundPoly, bitsBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_ofNat]

private theorem growth_monotone (p : Nat) {q q' b b' : Nat} (hq : q ≤ q') (hb : b ≤ b') :
    bitsBound p q b ≤ bitsBound p q' b' := by unfold bitsBound; gcongr

private theorem isolation_bound_step (p : Nat) {n n' b b' : Nat} (hn : n ≤ n') (hb : b ≤ b') :
    existsBitsBound p n b ≤ existsBitsBound p n' b' := by
  unfold existsBitsBound
  refine growth_monotone _ le_rfl (growth_monotone _ ?_ (Nat.add_le_add hn (growth_monotone _ ?_ hb)))
  · unfold Slots; omega
  · unfold rounds; omega

/-- For fixed prime and prefix depth, the constructed finite witness set
has at most `2^P(N)` elements for a natural-coefficient polynomial `P`. -/
theorem fixed_prime_witness_polynomial (p : Nat) (hp : 2 ≤ p) (d : Nat) :
    ∃ bound : Polynomial Nat, ∀ (qs : Quantifiers) (largest : Nat), depth qs = d → maxWidth qs ≤ largest →
      Fintype.card (PrefixWitness p qs) ≤ 2 ^ bound.eval largest := by
  refine ⟨prefixPoly p d, fun qs largest hd hm => (mod_prefix_card_bound p qs).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  subst d
  induction qs with
  | done => simp [prefixBits, prefixPoly, depth]
  | existsBits n rest ih | forallBits n rest ih =>
    have hn : n ≤ largest := (le_max_left _ _).trans hm
    have hr : maxWidth rest ≤ largest := (le_max_right _ _).trans hm
    simp only [depth, Nat.add_comm 1 (depth rest), prefixPoly, eval_bound, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have exact_form : bitsBound p 1 (bitsBound p 2 (bitsBound p (9 * (largest + 3))
        (largest + bitsBound p (16 * (largest + 4)) (bitsBound p 1 ((prefixPoly p (depth rest)).eval largest))))) =
        bitsBound p 1 (existsBitsBound p largest (bitsBound p 1 ((prefixPoly p (depth rest)).eval largest))) := by
      unfold existsBitsBound Slots
      rw [show 2 * rounds largest = 16 * (largest + 4) by unfold rounds; ring]
    rw [exact_form]
    first
    | change existsBitsBound p n (prefixBits p rest) ≤ _
      have hpad (m : Nat) : m ≤ bitsBound p 1 m := by
        have hb : 1 ≤ p - 1 := by omega
        have ht := Nat.mul_le_mul_right (m + 1) hb
        unfold bitsBound
        omega
      exact (isolation_bound_step p hn ((ih hr).trans (hpad _))).trans (hpad _)
    | change bitsBound p 1 (existsBitsBound p n (bitsBound p 1 (prefixBits p rest))) ≤ _
      exact growth_monotone p le_rfl (isolation_bound_step p hn (growth_monotone p le_rfl (ih hr)))

end NPOracle.PrimeModReadout
