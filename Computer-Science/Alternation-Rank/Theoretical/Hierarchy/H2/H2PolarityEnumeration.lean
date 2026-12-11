import Theoretical.Hierarchy.H2.H2PolarityCoverage
import Theoretical.LocalCert.LocalCertHash

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert SemanticGraph ActualRankEncoding ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {w n : Nat}

open ProjectionBucket

def place (s : Finset (Fin w)) (i : Fin w) := (s.filter fun j => j < i).card

theorem place_lt {s : Finset (Fin w)} {i : Fin w} (hi : i ∈ s) : place s i < s.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _, fun sub => (lt_irrefl i) (Finset.mem_filter.mp (sub hi)).2⟩

private theorem place_strict {s : Finset (Fin w)} {i j : Fin w} (hi : i ∈ s)
    (lt : i < j) : place s i < place s j := by
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_right _ ?_, ?_⟩
  · exact fun _ _ h => h.trans lt
  · intro sub
    exact (lt_irrefl i) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hi, lt⟩))).2

theorem place_injective {s : Finset (Fin w)} {i j : Fin w} (hi : i ∈ s) (hj : j ∈ s)
    (eq : place s i = place s j) : i = j :=
  le_antisymm (le_of_not_gt fun gt => (place_strict hj gt).ne eq.symm)
    (le_of_not_gt fun gt => (place_strict hi gt).ne eq)

def rest (s : Finset (Fin w)) (d : Nat) := s.filter fun i => d ≤ place s i

theorem rest_count (s : Finset (Fin w)) (d : Nat) : (rest s d).card ≤ s.card - d := by
  rw [← Finset.card_range (s.card - d)]
  apply Finset.card_le_card_of_injOn (fun i => place s i - d)
  · intro i h
    obtain ⟨hi, ge⟩ := Finset.mem_filter.mp h
    apply Finset.mem_range.mpr
    have := place_lt hi
    change place s i - d < _
    omega
  · intro i h j h' eq
    obtain ⟨hi, ge⟩ := Finset.mem_filter.mp h
    obtain ⟨hj, ge'⟩ := Finset.mem_filter.mp h'
    exact place_injective hi hj (by dsimp at eq; omega)

def variant (s : Finset (Fin w)) (r : Transcript w) (k : Nat) : Transcript w :=
  fun i => r i ^^ k.testBit (place s i)

/-- Enumerating d low bits of the counter allows arbitrary changes
on the first d mixed wires, in their order of appearance by index. -/
theorem match_prefix (s : Finset (Fin w)) (r x : Transcript w) {b d : Nat}
    (budget : 2^d ≤ b) (ok : ∀ i ∈ rest s d, r i = x i) :
    ∃ k : Fin b, ∀ i ∈ s, variant s r k.val i = x i := by
  classical
  let key : Transcript d := fun j => decide (∃ i ∈ s, place s i = j.val ∧ (r i ^^ x i) = true)
  refine ⟨⟨fromBits key, (fromBits_lt key).trans_le budget⟩, fun i hi => ?_⟩
  rw [variant, fromBits_testBit]
  split
  next h =>
    have ha : key ⟨place s i, h⟩ = (r i ^^ x i) := by
      rw [Bool.eq_iff_iff]
      unfold key
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨j,hj,eq,hit⟩
        rwa [place_injective hi hj eq.symm]
      exact fun hit => ⟨i,hi,rfl,hit⟩
    rw [ha]
    simp
  next h => exact (Bool.xor_false _).trans (ok _ (Finset.mem_filter.mpr ⟨hi, not_lt.mp h⟩))

def pool (b : Nat) (q : List Bool) (r : Transcript w) : Transcript (b * w) :=
  tableEquiv b w fun k => complete q (variant (tracked w q) r k.val)

def solve (b : Nat) (q : List Bool) (r : Transcript w) : Transcript w :=
  answer (pool b q r) q

theorem solve_ok (q : List Bool) (fits : q.length ≤ w) (x r : Transcript w)
    (sat : (paddedCircuit w q).eval x = true) {b d : Nat} (budget : 2^d ≤ b)
    (agree : ∀ i ∈ rest (tracked w q) d, r i = x i) :
    (paddedCircuit w q).eval (solve b q r) = true := by
  apply answer_valid
  obtain ⟨k, hk⟩ := match_prefix _ r x budget agree
  refine decide_eq_true ⟨k, ?_⟩
  rw [pool, readTable_tableEquiv]
  exact (subcube q fits ⟨x,sat⟩).2 x sat _ hk

theorem solves_small (q : List Bool) (fits : q.length ≤ w) (r : Transcript w)
    (sat : ∃ x, (paddedCircuit w q).eval x = true) {b : Nat} (budget : 2 ^ count q ≤ b) :
    (paddedCircuit w q).eval (solve b q r) = true := by
  have eq := (subcube q fits sat).1
  obtain ⟨x,hx⟩ := sat
  apply solve_ok q fits x r hx budget
  intro i hi
  obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hi
  have := place_lt mem
  omega

variable {Z : Type} {s : Z → List Bool} {W B K : Z → Nat} {q : Z → List Bool}

theorem place_timed (hw : Counts s W) (hq : Writes s q) (i : ∀ z, Fin (W z))
    (hi : Counts s (fun z => (i z).val)) :
    Counts s (fun z => place (tracked (W z) (q z)) (i z)) := by
  have j := Counts.column s W
  obtain ⟨p, n⟩ := signs_timed (hq.row W) j
  have le := j.lt (hq.ones.row W)
  have pre := j.lt (hi.row W)
  refine (hw.filter (fun z j =>
    (decide (j.val < (indexOnes.apply false (q z)).length) &&
      ((signs (q z) j.val).1 && (signs (q z) j.val).2)) && decide (j.val < (i z).val))
    ((le.and (p.and n)).and pre)).same fun z => ?_
  rw [place, tracked, Finset.filter_filter, Finset.card_filter]
  simp

theorem variant_timed (hw : Counts s W) (hq : Writes s q)
    (r : ∀ z, Transcript (W z)) (hr : Writes s (fun z => List.ofFn (r z))) (hk : Counts s K) :
    Writes s (fun z => List.ofFn (variant (tracked (W z) (q z)) (r z) (K z))) := by
  apply Writes.digits hw
  have col := Counts.column s W
  have ix := place_timed (hw.row W) (hq.row W) (fun z => z.2) col
  have bits := lowBits_of_counts (ix.add (Counts.constant _ 1)) (hk.row W)
  refine ((Tests.digit (hr.row W) (fun z => z.2) col).xor (bits.bit ix)).same fun z => ?_
  simp only [variant, lowBits, List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte,
    Option.getD_some]

theorem solve_timed (hb : Counts s B) (hw : Counts s W) (hq : Writes s q)
    (fits : ∀ z, (q z).length ≤ W z) (r : ∀ z, Transcript (W z))
    (hr : Writes s (fun z => List.ofFn (r z))) :
    Writes s (fun z => List.ofFn (solve (B z) (q z) (r z))) := by
  have variants := variant_timed (hw.row B) (hq.row B) _ (hr.row B) (Counts.column s B)
  have all := Family.flat_timed hb hw (fun z i => complete (q z)
    (variant (tracked (W z) (q z)) (r z) i.val)) (complete_timed (hw.row B) (hq.row B) _ variants)
  exact answer_writer hb hw (p := fun z => pool (B z) (q z) (r z)) all hq fits

open H2Closure.FirstAssignment (offset)

theorem solve_density (q : List Bool) (fits : q.length ≤ w) (r : Transcript w)
    (sat : ∃ x, (paddedCircuit w q).eval x = true) {b d : Nat} (budget : 2^d ≤ b) :
    2 ^ w ≤ 2 ^ (count q - d) * eventCount (Transcript w)
      (fun a => (paddedCircuit w q).eval (solve b q (offset a r)) = true) := by
  have card := rest_count (tracked w q) d
  rw [(subcube q fits sat).1] at card
  obtain ⟨x, ok⟩ := sat
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) card))
  apply Family.density_of_subcube _ _ (offset x r)
  intro a ha
  apply solve_ok q fits x _ ok budget
  intro j hj
  simp only [offset, ha j hj]
  simp

variable (A : PolynomialSATBatchDecision) (P : Polynomial Nat)

/-- Run a polynomial number of variants of a proposed answer.
The first candidate uses the proposal unchanged on every mixed bit. -/
def enumerate (G : Family A) : Family A where
  bits := G.bits
  length := G.length
  generate n a k q u := solve (P.eval n + 1) q (G.generate n a k q u)
  timed hn x hx r hr i hi k hk a ha :=
    solve_timed ((hn.eval P).add (Counts.constant _ 1)) (width_writer A (limit_writer hn))
      (occurrence_writer A hn x hx r hr i hi k hk)
      (fun _ => size A _ _ _ _) _ (G.timed hn x hx r hr i hi k hk a ha)

theorem enumerate_keeps (G : Family A) (a : G.Key n) (z : Index A n) (hit : G.covers a z) :
    (enumerate A P G).covers a z := by
  let r := G.propose (fun _ => true) z.1 z.2 a
  exact solve_ok (queryAt A z) (size A n _ z.1 z.2) r r hit
    (by simp : 2^0 ≤ P.eval n + 1) (fun i _ => rfl)

theorem enumerate_small (G : Family A) (a : G.Key n) (z : Index A n)
    (sat : ∃ y, valid A z y) (fits : 2 ^ count (queryAt A z) ≤ P.eval n + 1) :
    (enumerate A P G).covers a z :=
  solves_small (queryAt A z) (size A n _ z.1 z.2) _ sat fits

theorem enumerate_density (z : Index A n) (sat : ∃ x, valid A z x) {d : Nat}
    (budget : 2^d ≤ P.eval n + 1) :
    2 ^ width A (limit n) ≤ 2 ^ (count (queryAt A z) - d) *
      eventCount (Assignment A n) (fun a => (enumerate A P (Family.sampled A)).covers a z) := by
  let r := Family.preference A z.2 (queryAt A z) (view A (fun _ => true) z.1 z.2)
  simp only [Family.covers, Family.propose, enumerate, Family.sampled, valid]
  exact solve_density (queryAt A z) (size A n _ z.1 z.2) r sat budget

def saved (n : Nat) := Nat.log 2 (P.eval n + 1)

theorem enumerate_rate (n : Nat) :
    (enumerate A P (Family.sampled A)).rate n
      (2 ^ (limitMixed (width A (limit n)) - saved P n)) := by
  intro k _ bank _
  let G := enumerate A P (Family.sampled A)
  refine shared_of_density A (G.leftOver bank) (G.leftOver bank) (fun z h => h) G.covers ?_
  intro z hz
  have b : 2 ^ saved P n ≤ P.eval n + 1 := Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
  have l := Nat.sub_le_sub_right (count_le (queryAt A z) (size A n _ z.1 z.2)) (saved P n)
  exact (enumerate_density A P z hz.1 b).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))

/-- A miss is now confined to a satisfiable formula that has more
mixed variables than the enumeration budget can exhaust. -/
def difficult (n : Nat) (z : Index A n) :=
  (∃ y, valid A z y) ∧ P.eval n + 1 < 2 ^ count (queryAt A z)

theorem miss (G : Family A) {k : Nat} (bank : G.Bank n (k+1)) (z : Index A n)
    (h : (enumerate A P G).leftOver bank z) : difficult A P n z :=
  ⟨h.1, lt_of_not_ge fun le =>
    h.2 ⟨0, enumerate_small A P G (AdaptiveSATBlocks.readTable bank 0) z h.1 le⟩⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity

namespace NPOracle.H2Closure

open Polynomial BitOracleTime SATQueryCertificate RawSATBatch TodaExistential.Timed BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

theorem parity_mixed_rate (h : InBPPNPBatch parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ (P : Polynomial Nat) (n : Nat), (Polarity.enumerate A P (Family.sampled A)).rate n
        (2 ^ (Polarity.limitMixed (width A (limit n)) - Polarity.saved P n)) := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  exact ⟨A, acc, Polarity.enumerate_rate A⟩

theorem advice_of_few_mixed {A : PolynomialSATBatchDecision} (acc : Accurate A)
    (P : Polynomial Nat) (cut : Nat) (ok : ∀ n ≥ cut,
      4 * eventCount _ (Polarity.difficult A P n) ≤ Fintype.card (Sample A n)) :
    DeterministicAdvice parityLanguage := by
  let G := Family.sampled A
  apply advice_of_eventual_coverage (Polarity.enumerate A P G) acc 1 cut
  intro n ge
  rw [eval_one]
  let bank : G.Bank n 1 := fun _ => false
  exact ⟨bank, (Nat.mul_le_mul_left _ (eventCount_mono (Polarity.miss A P G bank))).trans (ok n ge)⟩

end NPOracle.H2Closure
