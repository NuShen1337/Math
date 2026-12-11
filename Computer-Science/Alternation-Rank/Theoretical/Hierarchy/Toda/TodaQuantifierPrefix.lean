import Theoretical.Hierarchy.Toda.TodaQuantifierPrefixModel
import Theoretical.Hierarchy.Toda.TodaQuantifierStep

namespace NPOracle.TodaExistential

private theorem negate_parity {w : Nat} (verify : Transcript w → Bool) :
    StaticParity.parity (negateVerifier verify) = !StaticParity.parity verify :=
  StaticParity.exact_static_readout (fun _ : Fin 1 => verify) _

private theorem truth_false (value : Bool) : ((!value) = true) ↔ value = false := by cases value <;> decide

private theorem double_negate_ne (a b : Bool) : ((!a) ≠ (!b)) ↔ a ≠ b := by cases a <;> cases b <;> decide

theorem randomized_universal_step {Seed : Type} [Fintype Seed] {outer leaf : Nat}
    (verify : Seed → Transcript outer → Transcript leaf → Bool) (truth : Transcript outer → Bool) (answer : Bool)
    (correct : answer = true ↔ ∀ x, truth x = true)
    (error : ∀ x, 3 * eventCount Seed (fun s => parityBit (verify s) x ≠ truth x) ≤ Fintype.card Seed) :
    3 * eventCount (AmplifiedSeed Seed outer × DoubleTape outer)
      (fun tape => StaticParity.parity (universalStep verify tape) ≠ answer) ≤
        Fintype.card (AmplifiedSeed Seed outer × DoubleTape outer) := by
  let negated (seed : Seed) (x : Transcript outer) := negateVerifier (verify seed x)
  have spec : (!answer) = true ↔ ∃ x, (!truth x) = true := by
    simp only [truth_false]
    constructor
    · intro hf
      by_contra! all
      have ht (x : Transcript outer) : truth x = true := by cases h : truth x with
        | false => exact False.elim (all x h)
        | true => rfl
      have h := correct.mpr ht
      rw [hf] at h
      cases h
    · rintro ⟨x, hx⟩
      cases h : answer with
      | false => rfl
      | true => have hc := (correct.mp h) x; rw [hc] at hx; cases hx
  have errors (x : Transcript outer) : 3 * eventCount Seed (fun s => parityBit (negated s) x ≠ !truth x) ≤ Fintype.card Seed := by
    have hn (s : Seed) : parityBit (negated s) x = !parityBit (verify s) x := negate_parity (verify s x)
    simp_rw [hn, double_negate_ne]
    exact error x
  have h := randomized_existential_step negated (fun x => !truth x) (!answer) spec errors
  have hs (tape : AmplifiedSeed Seed outer × DoubleTape outer) :
      (StaticParity.parity (universalStep verify tape) ≠ answer) ↔
        StaticParity.parity (existentialStep negated tape) ≠ !answer := by
    change StaticParity.parity (negateVerifier (existentialStep negated tape)) ≠ answer ↔ _
    rw [negate_parity]
    cases StaticParity.parity (existentialStep negated tape) <;> cases answer <;> decide
  simp_rw [hs]
  exact h

namespace Quantifiers

/-- A finite Boolean quantifier prefix reduces to one parity count with
bounded error. Each step introduces only a polynomial number of witness
positions and reuses the amplified inner seed across the candidates. -/
theorem randomized_parity_prefix (qs : Quantifiers) (body : Assignments qs → Bool) :
    3 * eventCount (Seed qs) (fun tape => StaticParity.parity (compile qs body tape) ≠ trueFor qs body) ≤ Fintype.card (Seed qs) := by
  induction qs with
  | done =>
    have leaf (b : Bool) : StaticParity.parity (fun _ : Transcript 0 => b) = b := by
      cases b <;> simp [StaticParity.parity, eventCount]
    change 3 * eventCount Unit (fun _ => StaticParity.parity (fun _ : Transcript 0 => body ()) ≠ body ()) ≤ _
    simp [leaf, eventCount]
  | existsBits n rest ih =>
    let v (tape : Seed rest) (x : Transcript n) := compile rest (fun ys => body (x, ys)) tape
    let truth (x : Transcript n) := trueFor rest (fun ys => body (x, ys))
    have hc : trueFor (.existsBits n rest) body = true ↔ ∃ x, truth x = true := by
      unfold trueFor truth
      exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    have he (x : Transcript n) : 3 * eventCount (Seed rest) (fun s => parityBit (v s) x ≠ truth x) ≤ Fintype.card (Seed rest) :=
      ih (fun ys => body (x, ys))
    exact randomized_existential_step v truth _ hc he
  | forallBits n rest ih =>
    let v (tape : Seed rest) (x : Transcript n) := compile rest (fun ys => body (x, ys)) tape
    let truth (x : Transcript n) := trueFor rest (fun ys => body (x, ys))
    have hc : trueFor (.forallBits n rest) body = true ↔ ∀ x, truth x = true := by
      unfold trueFor truth
      exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    have he (x : Transcript n) : 3 * eventCount (Seed rest) (fun s => parityBit (v s) x ≠ truth x) ≤ Fintype.card (Seed rest) :=
      ih (fun ys => body (x, ys))
    exact randomized_universal_step v truth _ hc he

end Quantifiers

end NPOracle.TodaExistential
