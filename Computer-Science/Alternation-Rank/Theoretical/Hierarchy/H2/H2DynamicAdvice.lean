import Theoretical.Hierarchy.H2.H2DynamicSearch

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue BitOracleCount H2Lowness
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search
open AdaptiveSATBlocks (readPair)

/-- Deterministic polynomial time with one string of advice per length.
Both the advice length and the evaluator have uniform clocks. -/
def DeterministicAdvice (L : List Bool → Prop) : Prop :=
  ∃ len : Nat → Nat, Counts (id : List Bool → List Bool) (fun w => len w.length) ∧
    ∃ f : (n : Nat) → Transcript n → Transcript (len n) → Bool,
      (∀ {X : Type} {s : X → List Bool} {n : X → Nat},
        Counts s n → ∀ (x : ∀ z, Transcript (n z)) (a : ∀ z, Transcript (len (n z))),
        Writes s (fun z => List.ofFn (x z)) → Writes s (fun z => List.ofFn (a z)) →
        Tests s (fun z => f (n z) (x z) (a z))) ∧
      ∀ n, ∃ a, ∀ x, f n x a = characteristic L (List.ofFn x)

theorem DeterministicAdvice.npsv {L : List Bool → Prop} (h : DeterministicAdvice L) :
    InNPSVPoly L := by
  obtain ⟨_, size, f, timed, ok⟩ := h
  exact deterministic_advice size f timed ok

open RawParityWitnessVerifierTM

variable {A : PolynomialSATBatchDecision} (G : Family A)

private theorem finite_lookup {Z : Type} {s w : Z → List Bool} (hw : Writes s w)
    (table : Finset (List Bool)) : Tests s (fun z => decide (w z ∈ table)) := by
  induction table using Finset.induction_on with
  | empty => exact (Tests.fixed _ false).same fun _ => by simp
  | @insert u table _ ih =>
    refine ((hw.equalWord (Writes.fixed _ u)).or ih).same fun z => ?_
    simp

/-- A fixed row and a key, with a clocked evaluation rule and a
finite lookup for exceptional lengths. -/
theorem advice_of_replay (A : PolynomialSATBatchDecision) (d : Nat → Nat)
    (hd : Counts (id : List Bool → List Bool) (fun w => d w.length))
    (f : ∀ {n}, Transcript n → Row A n → Transcript (d n) → Bool)
    (timed : ∀ {X : Type} {s : X → List Bool} {N : X → Nat}, Counts s N →
      ∀ (x : ∀ z, Transcript (N z)), Writes s (fun z => List.ofFn (x z)) →
      ∀ (r : ∀ z, Transcript (rowBits A (N z))), Writes s (fun z => List.ofFn (r z)) →
      ∀ (a : ∀ z, Transcript (d (N z))), Writes s (fun z => List.ofFn (a z)) →
        Tests s (fun z => f (x z) (Decode.row A (N z) (r z)) (a z)))
    (cut : Nat) (ok : ∀ n, cut ≤ n → ∃ (row : Row A n) (a : Transcript (d n)),
      ∀ x, f x row a = wordCircuitParity (List.ofFn x)) :
    DeterministicAdvice parityLanguage := by
  classical
  let short := (Finset.univ.filter (fun u : BoundedWord cut => parityLanguage u.val)).image Subtype.val
  let size := fun n => rowBits A n + d n
  let eval (n : Nat) (x : Transcript n) (a : Transcript (size n)) :=
    let pair := readPair (m := rowBits A n) (n := d n) a
    if decide (n < cut) then decide (List.ofFn x ∈ short) else f x (Decode.row A n pair.1) pair.2
  refine ⟨size, ?_, eval, ?_, ?_⟩
  · have hn := (Writes.input (id : List Bool → List Bool)).length
    exact (advice_size_writer A hn).1.add hd
  · intro X s n hn x a hx ha
    obtain ⟨hr, hp⟩ := Writes.blocks (n := fun z => d (n z)) (advice_size_writer A hn).1 ha
    exact (hn.lt (Counts.constant _ cut)).cond (finite_lookup hx short)
      (timed hn x hx _ hr _ hp)
  · intro n
    by_cases h : n < cut
    · refine ⟨fun _ => false, fun x => ?_⟩
      have mem : List.ofFn x ∈ short ↔ parityLanguage (List.ofFn x) := by
        simp only [short, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, ok, he⟩ => he ▸ ok,
          fun ok => ⟨⟨List.ofFn x, by simp [h.le]⟩, ok, rfl⟩⟩
      simp [eval, h, mem, characteristic]
    obtain ⟨r, a, good⟩ := ok n (not_lt.mp h)
    obtain ⟨row, hr⟩ := Decode.row_onto A n r
    obtain ⟨code, hc⟩ := pair_onto_bits _ _ (row, a)
    refine ⟨code, fun x => ?_⟩
    simp only [eval, hc, hr, h, decide_false, Bool.false_eq_true, ite_false, good]
    rw [Bool.eq_iff_iff]
    exact (@decide_eq_true_iff (parityLanguage (List.ofFn x)) (Classical.propDecidable _)).symm

/-- The residual bound already gives a deterministic evaluator for parity.
The advice stores the bank and one row of coins, with no SAT certificates. -/
theorem advice_of_eventual_coverage (acc : Accurate A) (B : Polynomial Nat)
    (cut : Nat) (low : ∀ n, cut ≤ n → ∃ bank : G.Bank n (B.eval n),
      4 * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n)) :
    DeterministicAdvice parityLanguage := by
  have hn := (Writes.input (id : List Bool → List Bool)).length
  refine advice_of_replay A (fun n => B.eval n * G.bits n) ((hn.eval B).mul (G.length hn))
    (fun x row bank => G.majority x row bank)
    (fun h => G.majority_writer h (h.eval B)) cut ?_
  intro n ge
  obtain ⟨bank, hp⟩ := low n ge
  have ok := G.simultaneous acc bank hp
  have ex : ∃ tapes, ∀ x, ¬ G.fails bank x tapes := by
    by_contra! all
    have e : eventCount _ (fun tapes => ∃ x, G.fails bank x tapes) =
        Fintype.card (Fin (trials A n) → Sample A n) := by simp [eventCount, all]
    rw [e] at ok
    have pos := Fintype.card_pos (α := Fin (trials A n) → Sample A n)
    omega
  obtain ⟨tapes, good⟩ := ex
  exact ⟨(tapes, 0), bank, fun x => (G.good_response x bank (tapes, 0) (good x)).1⟩

theorem advice_of_dynamic_coverage (acc : Accurate A) (B : Polynomial Nat)
    (low : ∀ n, ∃ bank : G.Bank n (B.eval n),
      4 * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n)) :
    DeterministicAdvice parityLanguage :=
  advice_of_eventual_coverage G acc B 0 (fun n _ => low n)

theorem bank_of_eventual_rate (P : Polynomial Nat) (cut : Nat)
    (progress : ∀ n, cut ≤ n → G.rate n (P.eval n)) :
    ∃ B : Polynomial Nat, ∀ n, cut ≤ n → ∃ bank : G.Bank n (B.eval n),
      scale A n * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n) := by
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hd := (parity_constraints_writer hn).degree
  have hs : Counts (id : List Bool → List Bool) (fun w => scale A w.length) :=
    (Counts.constant _ 6).mul (((copies_writer A hn).add hd).add (Counts.constant _ 1))
  obtain ⟨B, hb⟩ := unary_bound (f := fun n => P.eval n * scale A n * positions A n + 1)
    ((((hn.eval P).mul hs).mul (positions_writer A hn)).add (Counts.constant _ 1))
  exact ⟨B, fun n hn => G.build_bank (progress n hn) (B.eval n) (hb n)⟩

theorem bank_of_dynamic_rate (P : Polynomial Nat) (progress : ∀ n, G.rate n (P.eval n)) :
    ∃ B : Polynomial Nat, ∀ n, ∃ bank : G.Bank n (B.eval n),
      scale A n * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n) := by
  obtain ⟨B, ok⟩ := bank_of_eventual_rate G P 0 (fun n _ => progress n)
  exact ⟨B, fun n => ok n (Nat.zero_le _)⟩

theorem advice_of_eventual_rate (acc : Accurate A) (P : Polynomial Nat) (cut : Nat)
    (progress : ∀ n, cut ≤ n → G.rate n (P.eval n)) : DeterministicAdvice parityLanguage := by
  obtain ⟨B, ok⟩ := bank_of_eventual_rate G P cut progress
  apply advice_of_eventual_coverage G acc B cut
  intro n hn
  obtain ⟨bank, small⟩ := ok n hn
  have le : 4 ≤ scale A n := by unfold scale; omega
  exact ⟨bank, (Nat.mul_le_mul_right _ le).trans small⟩

/-- A single rate bound controls actual search on high thresholds and
also supplies a deterministic parity evaluator with polynomial advice. -/
theorem dynamic_rate_consequences (acc : Accurate A) (P : Polynomial Nat)
    (progress : ∀ n, G.rate n (P.eval n)) :
    (∃ B : Polynomial Nat, ∀ n, ∃ bank : G.Bank n (B.eval n), ∀ t,
      2 * Fintype.card (Tapes A n) ≤ 3 * eventCount _ (supported A t) →
        Fintype.card (Tapes A n) ≤ 6 * eventCount _ (G.wins bank t)) ∧
    DeterministicAdvice parityLanguage := by
  obtain ⟨B, bound⟩ := bank_of_dynamic_rate G P progress
  refine ⟨⟨B, fun n => ?_⟩, advice_of_dynamic_coverage G acc B fun n => ?_⟩
  · obtain ⟨bank, small⟩ := bound n
    exact ⟨bank, fun t high => G.search_success acc bank t high small⟩
  · obtain ⟨bank, small⟩ := bound n
    have le : 4 ≤ scale A n := by unfold scale; omega
    exact ⟨bank, (Nat.mul_le_mul_right _ le).trans small⟩

theorem h2_of_dynamic_rate (h : InBPPNPBatch parityLanguage) (acc : Accurate A)
    (P : Polynomial Nat) (progress : ∀ n, G.rate n (P.eval n)) : H2Collapse :=
  h2_collapse_npsv h (dynamic_rate_consequences G acc P progress).2.npsv

end NPOracle.H2Closure
