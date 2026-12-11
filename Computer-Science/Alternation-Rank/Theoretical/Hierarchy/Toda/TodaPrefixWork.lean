import Theoretical.Hierarchy.Toda.TodaPrefixWorkModel
import Theoretical.Hierarchy.Toda.TodaPrefixResources
import Theoretical.Machines.Core.StaticParityWork

namespace NPOracle.TodaExistential

open ParityIsolation

private theorem negate_work_result {n : Nat} (verify : Transcript n → Bool × Nat) (w : Transcript (StaticParity.arity 1 n)) :
    (negateWork verify w).1 = negateVerifier (fun w => (verify w).1) w :=
  StaticParity.evaluate_work_result _ _ _

private theorem amplify_work_result {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (tape : AmplifiedSeed Seed outer) (x : Transcript outer) (w : Transcript (StaticParity.arity (2 * rounds outer) leaf)) :
    (amplifyWork verify tape x w).1 = amplified (fun s x w => (verify s x w).1) tape x w :=
  StaticParity.evaluate_work_result _ _ _

private theorem isolate_work_result {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool × Nat)
    (tape : BatchTape outer) (w : Transcript (StaticParity.arity (Slots outer) (outer + leaf))) :
    (isolateWork verify tape w).1 = existentialVerifier (fun x w => (verify x w).1) tape w := by
  rw [isolateWork, StaticParity.evaluate_work_result, existentialVerifier]
  congr 1
  funext i bits
  let seed := (finProdFinEquiv (m := 9) (n := outer + 3)).symm i
  let input := splitWitness (outer := outer) (leaf := leaf) bits
  change (if hashValue (tape seed.1 seed.2) (assignmentVector input.1) = 0 then verify input.1 input.2 else (false, 0)).1 =
    (if hashValue (tape seed.1 seed.2) (assignmentVector input.1) = 0 then (verify input.1 input.2).1 else false)
  split <;> rfl

private theorem existential_work_result {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) (w : Transcript (nextWidth outer leaf)) :
    (existentialWork verify tape w).1 = existentialStep (fun s x w => (verify s x w).1) tape w := by
  change Transcript (StaticParity.arity 2 (StaticParity.arity (Slots outer) (outer + StaticParity.arity (2 * rounds outer) leaf))) at w
  rw [existentialWork, StaticParity.evaluate_work_result, existentialStep, twoIsolationVerifier]
  congr 1
  funext i bits
  rw [isolate_work_result]
  simp_rw [amplify_work_result]

private theorem universal_work_result {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) (w : Transcript (universalWidth outer leaf)) :
    (universalWork verify tape w).1 = universalStep (fun s x w => (verify s x w).1) tape w := by
  change Transcript (StaticParity.arity 1 (nextWidth outer (StaticParity.arity 1 leaf))) at w
  rw [universalWork, negate_work_result, universalStep]
  congr 1
  funext bits
  rw [existential_work_result]
  simp_rw [negate_work_result]

private theorem isolate_work_bound {outer leaf bound : Nat} (verify : Transcript outer → Transcript leaf → Bool × Nat)
    (h : ∀ x w, (verify x w).2 ≤ bound) (tape : BatchTape outer)
    (w : Transcript (StaticParity.arity (Slots outer) (outer + leaf))) : (isolateWork verify tape w).2 ≤ Slots outer * bound := by
  unfold isolateWork
  apply StaticParity.evaluate_work_bound
  intro i bits
  let slot := (finProdFinEquiv (m := 9) (n := outer + 3)).symm i
  let input := splitWitness (outer := outer) (leaf := leaf) bits
  change (if hashValue (tape slot.1 slot.2) (assignmentVector input.1) = 0 then verify input.1 input.2 else (false, 0)).2 ≤ bound
  split
  · exact h _ _
  · exact Nat.zero_le _

private theorem existential_work_bound {Seed : Type} {outer leaf bound : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (h : ∀ s x w, (verify s x w).2 ≤ bound) (tape : AmplifiedSeed Seed outer × DoubleTape outer)
    (w : Transcript (nextWidth outer leaf)) :
    (existentialWork verify tape w).2 ≤ 2 * Slots outer * (2 * rounds outer) * bound := by
  rw [show 2 * Slots outer * (2 * rounds outer) * bound = 2 * (Slots outer * ((2 * rounds outer) * bound)) by ac_rfl]
  unfold existentialWork
  apply StaticParity.evaluate_work_bound
  intro i bits
  refine isolate_work_bound _ ?_ _ _
  intro x witness
  exact StaticParity.evaluate_work_bound _ majority witness bound (fun j w => h (tape.1 j) x w)

private theorem negate_work_bound {n bound : Nat} (verify : Transcript n → Bool × Nat) (h : ∀ w, (verify w).2 ≤ bound)
    (w : Transcript (StaticParity.arity 1 n)) : (negateWork verify w).2 ≤ bound := by
  simpa only [negateWork, Nat.one_mul] using StaticParity.evaluate_work_bound (fun _ : Fin 1 => verify) (fun r => !r 0) w bound (fun _ => h)

private theorem universal_work_bound {Seed : Type} {outer leaf bound : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (h : ∀ s x w, (verify s x w).2 ≤ bound) (tape : AmplifiedSeed Seed outer × DoubleTape outer)
    (w : Transcript (universalWidth outer leaf)) :
    (universalWork verify tape w).2 ≤ 2 * Slots outer * (2 * rounds outer) * bound := by
  unfold universalWork
  refine negate_work_bound _ (fun w => existential_work_bound _ ?_ tape w) w
  intro s x
  exact negate_work_bound _ (h s x)

namespace Quantifiers

theorem compile_work_result (qs : Quantifiers) (body : Assignments qs → Bool) (tape : Seed qs) (w : Transcript (witnessWidth qs)) :
    (compileWork qs body tape w).1 = compile qs body tape w := by
  induction qs with
  | done => rfl
  | existsBits n rest ih =>
    change (Transcript n × Assignments rest) → Bool at body
    change AmplifiedSeed (Seed rest) n × DoubleTape n at tape
    change Transcript (nextWidth n (witnessWidth rest)) at w
    change (existentialWork (fun s x => compileWork rest (fun ys => body (x, ys)) s) tape w).1 =
      existentialStep (fun s x => compile rest (fun ys => body (x, ys)) s) tape w
    rw [existential_work_result]
    simp_rw [ih]
  | forallBits n rest ih =>
    change (Transcript n × Assignments rest) → Bool at body
    change AmplifiedSeed (Seed rest) n × DoubleTape n at tape
    change Transcript (universalWidth n (witnessWidth rest)) at w
    change (universalWork (fun s x => compileWork rest (fun ys => body (x, ys)) s) tape w).1 =
      universalStep (fun s x => compile rest (fun ys => body (x, ys)) s) tape w
    rw [universal_work_result]
    simp_rw [ih]

/-- This counts calls to the original Boolean body. The remaining checks
are witness decoding, local hash evaluations, and Boolean readout. -/
theorem compile_work_bound (qs : Quantifiers) (body : Assignments qs → Bool) (tape : Seed qs) (w : Transcript (witnessWidth qs)) :
    (compileWork qs body tape w).2 ≤ callsBound qs := by
  induction qs with
  | done => exact le_rfl
  | existsBits n rest ih =>
    rw [compileWork, callsBound]
    exact existential_work_bound _ (fun s x w => ih (fun ys => body (x, ys)) s w) tape w
  | forallBits n rest ih =>
    rw [compileWork, callsBound]
    exact universal_work_bound _ (fun s x w => ih (fun ys => body (x, ys)) s w) tape w

theorem calls_at_depth (qs : Quantifiers) (largest : Nat) (h : maxWidth qs ≤ largest) :
    callsBound qs ≤ (2 * (9 * (largest + 3)) * (16 * (largest + 4))) ^ depth qs := by
  induction qs with
  | done => rfl
  | existsBits n rest ih | forallBits n rest ih =>
    have hn : n ≤ largest := (le_max_left _ _).trans h
    have hr : maxWidth rest ≤ largest := (le_max_right _ _).trans h
    change 2 * Slots n * (2 * rounds n) * callsBound rest ≤ (2 * (9 * (largest + 3)) * (16 * (largest + 4))) ^ (1 + depth rest)
    rw [pow_add, pow_one]
    apply Nat.mul_le_mul _ (ih hr)
    unfold Slots rounds
    rw [show 2 * (8 * (n + 4)) = 16 * (n + 4) by omega]
    gcongr

end Quantifiers

end NPOracle.TodaExistential
