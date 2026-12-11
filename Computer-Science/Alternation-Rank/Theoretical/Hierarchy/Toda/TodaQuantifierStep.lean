import Theoretical.Hierarchy.Toda.TodaQuantifierStepModel
import Theoretical.Hierarchy.Toda.TodaRandomExistential
import Theoretical.Machines.Core.StaticParity
import Theoretical.Hierarchy.Advice.OracleAmplification

namespace NPOracle.TodaExistential

open AdaptiveParityFlatten ParityIsolation

private theorem amplifies_point {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool)
    (tapes : AmplifiedSeed Seed outer) (x : Transcript outer) :
    StaticParity.parity (amplified verify tapes x) = majority (fun i => parityBit (verify (tapes i)) x) :=
  StaticParity.exact_static_readout _ majority

private theorem failed_majority {Seed : Type} {r : Nat} (f : Seed → Bool) (answer : Bool) (tapes : Fin (2 * r) → Seed)
    (hbad : majority (fun i => f (tapes i)) ≠ answer) :
    r ≤ repetitionErrors (fun seed => f seed ≠ answer) tapes := by
  classical
  cases answer with
  | false =>
    have hm : majority (fun i => f (tapes i)) = true := by cases h : majority _ <;> simp_all
    have h := of_decide_eq_true hm
    change r < ∑ i, if f (tapes i) then 1 else 0 at h
    refine h.le.trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by cases he : f (tapes i) <;> simp [indicator, he]
  | true =>
    have hm : majority (fun i => f (tapes i)) = false := by cases h : majority _ <;> simp_all
    have h := of_decide_eq_false hm
    change ¬r < ∑ i, if f (tapes i) then 1 else 0 at h
    have total : (∑ i, if f (tapes i) then 1 else 0) + repetitionErrors (fun seed => f seed ≠ true) tapes = 2 * r := by
      rw [repetitionErrors, ← Finset.sum_add_distrib]
      calc
        _ = ∑ _ : Fin (2 * r), 1 := Finset.sum_congr rfl fun i _ => by cases he : f (tapes i) <;> simp [indicator]
        _ = _ := by simp
    omega

private theorem amplified_scaled_bound {Seed : Type} [Fintype Seed] {outer leaf : Nat}
    (verify : Seed → Transcript outer → Transcript leaf → Bool) (x : Transcript outer) (truth : Bool)
    (error : 3 * eventCount Seed (fun s => parityBit (verify s) x ≠ truth) ≤ Fintype.card Seed) :
    (16 * 2 ^ outer) * eventCount (AmplifiedSeed Seed outer) (fun tapes => StaticParity.parity (amplified verify tapes x) ≠ truth) ≤
      Fintype.card (AmplifiedSeed Seed outer) := by
  have h := independent_majority_failure (fun seed => parityBit (verify seed) x ≠ truth) (rounds outer) error
  have hsub := eventCount_mono (α := AmplifiedSeed Seed outer) (fun tapes ht =>
    failed_majority (fun seed => parityBit (verify seed) x) truth tapes (amplifies_point verify tapes x ▸ ht))
  have hsize : (Fintype.card (AmplifiedSeed Seed outer) : ℝ) = (Fintype.card Seed : ℝ) ^ (2 * rounds outer) := by
    simp [Nat.cast_pow]
  have hpow : (8 / 9 : ℝ) ^ rounds outer ≤ (1 / 2 : ℝ) ^ (outer + 4) := by
    rw [rounds, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  let err := eventCount (AmplifiedSeed Seed outer) (fun tapes => StaticParity.parity (amplified verify tapes x) ≠ truth)
  have he : (err : ℝ) ≤ (1 / 2 : ℝ) ^ (outer + 4) * (Fintype.card (AmplifiedSeed Seed outer) : ℝ) := by
    rw [hsize]
    exact (Nat.cast_le.mpr hsub).trans (h.trans (mul_le_mul_of_nonneg_right hpow (by positivity)))
  have hk : (16 * 2 ^ outer : ℝ) * (1 / 2 : ℝ) ^ (outer + 4) = 1 := by
    rw [pow_add]
    calc
      _ = (16 * (1 / 2 : ℝ) ^ 4) * (2 ^ outer * (1 / 2 : ℝ) ^ outer) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have result : (16 * 2 ^ outer : ℝ) * err ≤ Fintype.card (AmplifiedSeed Seed outer) := by
    calc
      _ ≤ (16 * 2 ^ outer : ℝ) * ((1 / 2 : ℝ) ^ (outer + 4) * (Fintype.card (AmplifiedSeed Seed outer) : ℝ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by rw [← mul_assoc, hk, one_mul]
  exact_mod_cast result

private theorem amplified_simultaneous {Seed : Type} [Fintype Seed] {outer leaf : Nat}
    (verify : Seed → Transcript outer → Transcript leaf → Bool) (truth : Transcript outer → Bool)
    (error : ∀ x, 3 * eventCount Seed (fun s => parityBit (verify s) x ≠ truth x) ≤ Fintype.card Seed) :
    9 * eventCount (AmplifiedSeed Seed outer) (wrongSomewhere (amplified verify) truth) ≤ Fintype.card (AmplifiedSeed Seed outer) := by
  classical
  let Ω := AmplifiedSeed Seed outer
  let bad (x : Transcript outer) := @Finset.filter Ω (fun tape => parityBit (amplified verify tape) x ≠ truth x)
    (fun _ => Classical.propDecidable _) Finset.univ
  let wrong := @Finset.filter Ω (wrongSomewhere (amplified verify) truth) (fun _ => Classical.propDecidable _) Finset.univ
  have eq : wrong = (Finset.univ : Finset (Transcript outer)).biUnion bad := by
    ext tape
    simp only [wrong, wrongSomewhere, bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  have one (x : Transcript outer) : (16 * 2 ^ outer) * (bad x).card ≤ Fintype.card Ω :=
    amplified_scaled_bound verify x (truth x) (error x)
  have hscaled : (16 * 2 ^ outer) * wrong.card ≤ 2 ^ outer * Fintype.card Ω := by
    rw [eq]
    calc
      _ ≤ (16 * 2 ^ outer) * ∑ x : Transcript outer, (bad x).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ x : Transcript outer, (16 * 2 ^ outer) * (bad x).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Transcript outer, Fintype.card Ω := Finset.sum_le_sum fun x _ => one x
      _ = _ := by simp
  rw [show (16 * 2 ^ outer) * wrong.card = 2 ^ outer * (16 * wrong.card) by ac_rfl] at hscaled
  have hc := Nat.le_of_mul_le_mul_left hscaled (Nat.pow_pos (by decide))
  change 9 * wrong.card ≤ Fintype.card Ω
  omega

private theorem existential_verified {outer leaf : Nat} (v : Transcript outer → Transcript leaf → Bool) (tape : BatchTape outer) :
    StaticParity.parity (existentialVerifier v tape) = existentialParity v tape := by
  let inner (i : Fin (Slots outer)) (bits : Transcript (outer + leaf)) := (existentialProgram v tape).accepts i (zeros i.val) bits
  have computed : StaticParity.parity (existentialVerifier v tape) = (List.ofFn fun i => StaticParity.parity (inner i)).any id :=
    StaticParity.exact_static_readout inner (fun replies => (List.ofFn replies).any id)
  rw [computed, existentialParity, adaptive_parity_flatten_bits]
  have h (i : Fin (Slots outer)) : truthfulReplies (existentialProgram v tape) i =
      StaticParity.parity ((existentialProgram v tape).accepts i (zeros i.val)) :=
    truthful_consistent (existentialProgram v tape) i
  change (List.ofFn (fun i => StaticParity.parity (inner i))).any id = (List.ofFn (truthfulReplies (existentialProgram v tape))).any id
  rw [funext h]
  rfl

private theorem two_isolation_verified {outer leaf : Nat} (v : Transcript outer → Transcript leaf → Bool) (tape : DoubleTape outer) :
    StaticParity.parity (twoIsolationVerifier v tape) = repeatedExistential v tape := by
  rw [twoIsolationVerifier, StaticParity.exact_static_readout]
  change (StaticParity.parity (existentialVerifier v tape.1) || StaticParity.parity (existentialVerifier v tape.2)) = _
  rw [existential_verified, existential_verified, repeatedExistential]

/-- One finite Toda existential step. Starting from any shared-randomness
parity verifier with error at most one third per candidate, amplify on
linearly many tapes and isolate under two independent hash tapes. The
conclusion is again one Boolean witness parity test with error at most one
third, allowing this construction to be iterated. -/
theorem randomized_existential_step {Seed : Type} [Fintype Seed] {outer leaf : Nat}
    (verify : Seed → Transcript outer → Transcript leaf → Bool) (truth : Transcript outer → Bool) (answer : Bool)
    (correct : answer = true ↔ ∃ x, truth x = true)
    (error : ∀ x, 3 * eventCount Seed (fun s => parityBit (verify s) x ≠ truth x) ≤ Fintype.card Seed) :
    3 * eventCount (AmplifiedSeed Seed outer × DoubleTape outer)
      (fun tape => StaticParity.parity (existentialStep verify tape) ≠ answer) ≤
        Fintype.card (AmplifiedSeed Seed outer × DoubleTape outer) := by
  have semantics (tape : AmplifiedSeed Seed outer × DoubleTape outer) :
      StaticParity.parity (existentialStep verify tape) = sharedExistential (amplified verify) tape :=
    two_isolation_verified (amplified verify tape.1) tape.2
  simp_rw [semantics]
  exact shared_seed_existential (amplified verify) truth answer correct (amplified_simultaneous verify truth error)

theorem next_width_exact (outer leaf : Nat) :
    nextWidth outer leaf = 2 * (9 * (outer + 3) * (outer + (16 * (outer + 4)) * (leaf + 2) + 2) + 2) := by
  simp only [nextWidth, StaticParity.arity_eq, Slots, rounds]
  ring

end NPOracle.TodaExistential
