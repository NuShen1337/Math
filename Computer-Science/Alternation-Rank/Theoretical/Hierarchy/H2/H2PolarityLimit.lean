import Theoretical.Hierarchy.H2.H2PolarityProgram
import Theoretical.Hierarchy.H2.H2PinnedLowerBound

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert SemanticGraph ActualRankEncoding ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {w n : Nat}

open Pinned Family
open H2Closure.FirstAssignment (offset)

theorem both_signs (x : Transcript n) (i : Fin n) :
    signs (pin x) i.val = (true,true) := by
  rw [pin, formula, signs_eq]
  have hi : formulaPolarity false (atom x i) i = (true, true) := by
    simp [atom, UnboundedFormula.agree, UnboundedFormula.either, UnboundedFormula.both,
      formulaPolarity, List.finRange_succ]
  apply Prod.ext <;> simp only [formulaPolarity, List.any_eq_true] <;>
    exact ⟨i, List.mem_finRange i, by rw [hi]⟩

private theorem place_pin (x : Transcript n) (le : n ≤ w) (i : Fin n) :
    place (tracked w (pin x)) (i.castLE le) = i.val := by
  have h : (tracked w (pin x)).filter (fun j => j < i.castLE le) =
      Finset.Iio (i.castLE le) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Iio]
    refine and_iff_right_of_imp fun hj => ?_
    have hjn : j.val < n := lt_trans hj i.isLt
    have hn : (indexOnes.apply false (pin x)).length = n :=
      (readUnary_some_vals (readUnary_encode n (encodeFormula (formula x).formula))).1
    have both : signs (pin x) j.val = (true,true) := both_signs x ⟨j.val,hjn⟩
    simp [tracked, hn, hjn, both]
  rw [place, h]
  simp

def flipKey (k : Nat) (a : Transcript w) : Transcript w :=
  fun i => a i ^^ k.testBit i.val

theorem test_pin (x : Transcript n) (le : n ≤ w) (a r : Transcript w) (k : Nat) :
    (paddedCircuit w (pin x)).eval
      (complete (pin x) (variant (tracked w (pin x)) (offset a r) k)) = true ↔
      (paddedCircuit w (pin x)).eval (offset (flipKey k a) r) = true := by
  rw [pin_eval _ _ le, pin_eval _ _ le]
  have eq : padCoinPrefix le (complete (pin x)
      (variant (tracked w (pin x)) (offset a r) k)) = padCoinPrefix le (offset (flipKey k a) r) := by
    funext i
    simp only [padCoinPrefix, complete, variant, place_pin, offset, flipKey,
      Fin.val_castLE, both_signs, Bool.not_true, Bool.false_or, Bool.true_and]
    exact Bool.xor_right_comm _ _ _
  rw [eq]

private theorem solve_pin (x : Transcript n) (le : n ≤ w) (a r : Transcript w) (b : Nat)
    (yes : (paddedCircuit w (pin x)).eval (solve b (pin x) (offset a r)) = true) :
    (paddedCircuit w (pin x)).eval (fun _ => false) = true ∨
      ∃ k : Fin b, (paddedCircuit w (pin x)).eval (offset (flipKey k.val a) r) = true := by
  by_cases h : hit (pool b (pin x) (offset a r)) (pin x) = true
  · obtain ⟨k,hk⟩ := of_decide_eq_true h
    rw [pool, readTable_tableEquiv] at hk
    exact .inr ⟨k,(test_pin x le _ _ _).mp hk⟩
  left
  have eq : solve b (pin x) (offset a r) = fun _ => false := by
    funext j
    apply Bool.eq_false_iff.mpr
    intro bit
    obtain ⟨i,p,_,_⟩ := of_decide_eq_true bit
    exact h (decide_eq_true ⟨i,p⟩)
  rwa [eq] at yes

variable {B : PolynomialSATBatchDecision} (P : Polynomial Nat)

def scan (A : PolynomialSATBatchDecision) := enumerate A P (sampled A)

private theorem pin_subset (starts : Starts B) (a : Assignment B n) (u : Sample B n)
    (ok : (scan P B).covers a (u,firstSlot B n)) :
    (constant B).covers (fun _ => false) (u,firstSlot B n) ∨
      ∃ k : Fin (P.eval n + 1), (sampled B).covers (flipKey k.val a) (u,firstSlot B n) := by
  obtain ⟨d,r⟩ := u
  let q := occurrence B n (fun _ => true) (d,r) (firstSlot B n)
  let seed := preference B (firstSlot B n) q (view B (fun _ => true) (d,r) (firstSlot B n))
  let w := width B (limit n)
  change (paddedCircuit w q).eval (solve (P.eval n + 1) q (offset a seed)) = true at ok
  change (paddedCircuit w q).eval (fun _ => false) = true ∨
    ∃ k : Fin (P.eval n + 1), (paddedCircuit w q).eval (offset (flipKey k.val a) seed) = true
  obtain ⟨le, e⟩ := read_slot B starts (fun _ => true) d r 0 (column n) (rep n)
  have code : q = pin (padCoinPrefix le (r (rep n))) := e
  have small : q.length ≤ w := size B n _ _ _
  rw [code] at ok small ⊢
  exact solve_pin _ ((pin_le _).trans small) a seed _ ok

theorem scan_bound (starts : Starts B) (n : Nat) (a : (scan P B).Key n) :
    2^n * eventCount (Sample B n) (fun u => (scan P B).covers a (u,firstSlot B n)) ≤
      (P.eval n + 2) * Fintype.card (Sample B n) := by
  change Assignment B n at a
  let F (u : Sample B n) := (constant B).covers (fun _ => false) (u,firstSlot B n)
  let E (k : Fin (P.eval n + 1)) (u : Sample B n) :=
    (sampled B).covers (flipKey k.val a) (u,firstSlot B n)
  have bound : eventCount (Sample B n) (fun u => (scan P B).covers a (u,firstSlot B n)) ≤
      eventCount _ F + ∑ k, eventCount _ (E k) := by
    refine (eventCount_mono (Q := fun u => F u ∨ ∃ k, E k u) (pin_subset P starts a)).trans ?_
    simpa only [Fin.sum_univ_succ, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ] using
      eventCount_union_fin (Fin.cons F E)
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [Nat.mul_add, Finset.mul_sum]
  have first : 2^n * eventCount _ F ≤ Fintype.card (Sample B n) :=
    blind_bound starts (blind_constant B n) (fun _ => false)
  have next (k) : 2^n * eventCount _ (E k) ≤ Fintype.card (Sample B n) :=
    blind_bound starts (blind_sampled B starts n) (flipKey k.val a)
  exact (Nat.add_le_add first (Finset.sum_le_sum fun k _ => next k)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)

theorem scan_limit (starts : Starts B) (Q : Polynomial Nat) (cut : Nat) :
    ∃ n ≥ cut, ¬ (scan P B).meanRate n (Q.eval n) := by
  obtain ⟨n, ge, bad⟩ := no_rate_of_bound (G := scan P B) starts (P + 2)
    (fun n a => by rw [eval_add, eval_ofNat]; exact scan_bound P starts n a) Q cut
  exact ⟨n, ge, mt ((scan P B).mean_iff_rate _).mp bad⟩

/-- First try the block of this very call, then try the mixed-variable
enumeration. The direct test cannot reduce the coverage of the scan. -/
def combined (A : PolynomialSATBatchDecision) := withCoins (scan P A)

theorem combined_rate (A : PolynomialSATBatchDecision) (n : Nat) :
    (combined P A).rate n (2 ^ (limitMixed (width A (limit n)) - saved P n)) := by
  intro k _ bank _
  let G := combined P A
  refine shared_of_density A (G.leftOver bank) (G.leftOver bank) (fun z h => h) G.covers ?_
  intro z hz
  have b : 2 ^ saved P n ≤ P.eval n + 1 := Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
  have l := Nat.sub_le_sub_right (count_le (queryAt A z) (size A n _ z.1 z.2)) (saved P n)
  refine (enumerate_density A P z hz.1 b).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) (eventCount_mono ?_))
  intro a h
  exact (covers_coins (scan P A) a z).mpr (.inr h)

/-- The obstacle concerns one algorithm. The same batch has a
polynomial-time solution for the entire added block using its coins. -/
theorem parity_scan_limit (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧ Starts A ∧
      ∀ (P : Polynomial Nat),
        (∀ (Q : Polynomial Nat) (cut : Nat), ∃ n ≥ cut, ¬ (scan P A).meanRate n (Q.eval n)) ∧
        ∀ n (a : (combined P A).Key n) (u : Sample A n) (j : Fin (degree n + 1))
          (i : Fin (arity n)) (s : Fin (copies n)), (combined P A).covers a (u, slot A j i s) := by
  obtain ⟨A, acc, _, _, _, starts⟩ := H2Closure.parity_pinned_batch h
  exact ⟨A, acc, starts, fun P => ⟨scan_limit P starts,
    fun _ a u j i s => covers_slot (scan P A) starts a u j i s⟩⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity
