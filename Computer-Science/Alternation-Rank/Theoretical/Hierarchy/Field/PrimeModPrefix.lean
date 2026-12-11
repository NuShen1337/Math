import Theoretical.Hierarchy.Field.PrimeModPrefixModel
import Theoretical.Hierarchy.Field.PrimeModQuantifierStep
import Theoretical.Hierarchy.Advice.SharedBooleanSeed
import Theoretical.Hierarchy.Toda.TodaPrefixCoins

namespace NPOracle.PrimeModReadout

open FixedModCounting ParityIsolation TodaExistential Quantifiers

theorem randomized_mod_exists_step {p n : Nat} [Fact p.Prime] {Seed W : Type} [Fintype Seed] [Fintype W]
    (verify : Seed → Transcript n → W → Bool) (truth : Transcript n → Bool) (answer : Bool)
    (hc : answer = true ↔ ∃ x, truth x = true)
    (h : ∀ x, 3 * eventCount Seed (fun seed => nonzeroMod p (verify seed x) ≠ truth x) ≤ Fintype.card Seed) :
    3 * eventCount (AmplifiedSeed Seed n × DoubleTape n) (fun tape => nonzeroMod p (existsStep (p := p) verify tape) ≠ answer) ≤
        Fintype.card (AmplifiedSeed Seed n × DoubleTape n) := by
  let bad (seed : AmplifiedSeed Seed n) := ∃ x, majority (fun i => nonzeroMod p (verify (seed i) x)) ≠ truth x
  let trial (seed : AmplifiedSeed Seed n) (tape : BatchTape n) := nonzeroMod p (modExistentialVerifier (p := p) (amplify (p := p) verify seed) tape)
  have probability : 9 * eventCount (AmplifiedSeed Seed n) bad ≤ Fintype.card (AmplifiedSeed Seed n) :=
    majority_simultaneous (fun seed x => nonzeroMod p (verify seed x)) truth h
  have agrees (s : AmplifiedSeed Seed n) (hs : ¬bad s) (x : Transcript n) :
      nonzeroMod p (amplify (p := p) verify s x) = truth x := by
    rw [amplify_mod_result]
    by_contra hx
    exact hs ⟨x, hx⟩
  have yes (hy : answer = true) (s : AmplifiedSeed Seed n) (hs : ¬bad s) :
      3 * eventCount (BatchTape n) (fun t => trial s t = false) ≤ Fintype.card (BatchTape n) := by
    obtain ⟨x, hx⟩ := hc.mp hy
    exact (prime_mod_existential_lifting (amplify (p := p) verify s)).1 ⟨x, (agrees s hs x).trans hx⟩
  have no (hn : answer = false) (s : AmplifiedSeed Seed n) (hs : ¬bad s) (tape : BatchTape n) : trial s tape = false := by
    have hf (x : Transcript n) : truth x = false := by
      cases ht : truth x with
      | false => rfl
      | true => have ht' := hc.mpr ⟨x, ht⟩; rw [hn] at ht'; cases ht'
    exact (prime_mod_existential_lifting (amplify (p := p) verify s)).2 (fun x => (agrees s hs x).trans (hf x)) tape
  have semantics (tape : AmplifiedSeed Seed n × DoubleTape n) :
      nonzeroMod p (existsStep (p := p) verify tape) = (trial tape.1 tape.2.1 || trial tape.1 tape.2.2) :=
    twice_isolate_mod_result (amplify (p := p) verify tape.1) tape.2
  simp_rw [semantics]
  exact double_trial_shared_seed bad trial answer probability yes no

private theorem opposite (a b : Bool) : ((!a) ≠ (!b)) ↔ a ≠ b := by cases a <;> cases b <;> decide

theorem randomized_mod_forall_step {p n : Nat} [Fact p.Prime] {Seed W : Type} [Fintype Seed] [Fintype W]
    (verify : Seed → Transcript n → W → Bool) (truth : Transcript n → Bool) (answer : Bool)
    (hc : answer = true ↔ ∀ x, truth x = true)
    (h : ∀ x, 3 * eventCount Seed (fun seed => nonzeroMod p (verify seed x) ≠ truth x) ≤ Fintype.card Seed) :
    3 * eventCount (AmplifiedSeed Seed n × DoubleTape n) (fun tape => nonzeroMod p (forallStep (p := p) verify tape) ≠ answer) ≤
        Fintype.card (AmplifiedSeed Seed n × DoubleTape n) := by
  let negated (s : Seed) (x : Transcript n) := negate (p := p) (verify s x)
  have hc' : (!answer) = true ↔ ∃ x, (!truth x) = true := by
    have tf (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
    simp only [tf]
    constructor
    · intro hf
      by_contra! all
      have ht (x : Transcript n) : truth x = true := by cases hx : truth x with
        | false => exact False.elim (all x hx)
        | true => rfl
      have contradiction := hc.mpr ht
      rw [hf] at contradiction
      cases contradiction
    · rintro ⟨x, hx⟩
      cases hw : answer with
      | false => rfl
      | true => have ht := (hc.mp hw) x; rw [ht] at hx; cases hx
  have h' (x : Transcript n) : 3 * eventCount Seed (fun s => nonzeroMod p (negated s x) ≠ !truth x) ≤ Fintype.card Seed := by
    have hneg (s : Seed) : nonzeroMod p (negated s x) = !nonzeroMod p (verify s x) := negate_mod_result (verify s x)
    simp_rw [hneg, opposite]
    exact h x
  have result := randomized_mod_exists_step negated (fun x => !truth x) (!answer) hc' h'
  have eq (tape : AmplifiedSeed Seed n × DoubleTape n) : (nonzeroMod p (forallStep (p := p) verify tape) ≠ answer) ↔
      nonzeroMod p (existsStep (p := p) negated tape) ≠ !answer := by
    change nonzeroMod p (negate (p := p) (existsStep (p := p) negated tape)) ≠ answer ↔ _
    rw [negate_mod_result]
    cases nonzeroMod p (existsStep (p := p) negated tape) <;> cases answer <;> decide
  simp_rw [eq]
  exact result

/-- Toda–Ogiwara's prime-modulus finite quantifier construction, using
the same shared tapes and hash schedules for every fixed prime. -/
theorem randomized_mod_prefix (p : Nat) [Fact p.Prime] (qs : Quantifiers) (body : Assignments qs → Bool) :
    3 * eventCount (Seed qs) (fun tape => nonzeroMod p (prefixVerifier p qs body tape) ≠ trueFor qs body) ≤ Fintype.card (Seed qs) := by
  induction qs with
  | done =>
    have leaf (b : Bool) : nonzeroMod p (fun _ : Unit => b) = b := by
      have hp := (Fact.out (p := p.Prime)).one_lt
      cases b <;> simp [nonzeroMod, eventCount, Nat.mod_eq_of_lt hp]
    change 3 * eventCount Unit (fun _ => nonzeroMod p (fun _ : Unit => body ()) ≠ body ()) ≤ _
    simp [leaf, eventCount]
  | existsBits n rest ih =>
    let v (tape : Seed rest) (x : Transcript n) := prefixVerifier p rest (fun ys => body (x, ys)) tape
    let truth (x : Transcript n) := trueFor rest (fun ys => body (x, ys))
    have hc : trueFor (.existsBits n rest) body = true ↔ ∃ x, truth x = true :=
      Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    exact randomized_mod_exists_step v truth _ hc (fun x => ih (fun ys => body (x, ys)))
  | forallBits n rest ih =>
    let v (tape : Seed rest) (x : Transcript n) := prefixVerifier p rest (fun ys => body (x, ys)) tape
    let truth (x : Transcript n) := trueFor rest (fun ys => body (x, ys))
    have hc : trueFor (.forallBits n rest) body = true ↔ ∀ x, truth x = true :=
      Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    exact randomized_mod_forall_step v truth _ hc (fun x => ih (fun ys => body (x, ys)))

theorem mod_prefix_card_bound (p : Nat) (qs : Quantifiers) : Fintype.card (PrefixWitness p qs) ≤ 2 ^ prefixBits p qs := by
  induction qs with
  | done => exact Fintype.card_unit.le
  | existsBits n rest ih => exact exists_card_bound (p := p) (outer := n) ih
  | forallBits n rest ih => exact flat_card_bound (exists_card_bound (outer := n) (flat_card_bound ih))

end NPOracle.PrimeModReadout
