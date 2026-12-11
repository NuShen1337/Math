import Theoretical.Hierarchy.Advice.RawParityWitnessModel
import Theoretical.Hierarchy.Advice.RawParityDecisionBounds
import Theoretical.Witness.WitnessProbability

open scoped BigOperators

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit

private def extendWitness {n width : Nat} (x : Fin n → Bool) (i : Fin width) : Bool :=
  if hi : i.val < n then x ⟨i.val, hi⟩ else false

private theorem restrict_extend_witness {n width : Nat} (h : n ≤ width) (x : Fin n → Bool) :
    (fun i : Fin n => extendWitness (width := width) x (i.castLE h)) = x := by
  funext i
  simp [extendWitness, i.isLt]

private theorem extend_witness_padding {n width : Nat} (x : Fin n → Bool) (i : Fin width) (hi : n ≤ i.val) :
    extendWitness x i = false := by simp [extendWitness, Nat.not_lt.mpr hi]

/-- Extend satisfying inputs by the unique legal zero padding. This
equivalence preserves the full natural number of witnesses. -/
def circuit_witness_equiv {n width : Nat} (h : n ≤ width) (C : BooleanCircuit n) :
    {w : Fin width → Bool // circuitWitnessAtWidth h C w = true} ≃ {x : Fin n → Bool // C.eval x = true} where
  toFun w := ⟨fun i => w.val (i.castLE h), (Bool.and_eq_true_iff.mp w.property).1⟩
  invFun x := ⟨extendWitness x.val, by
    unfold circuitWitnessAtWidth
    rw [restrict_extend_witness h x.val]
    exact Bool.and_eq_true_iff.mpr ⟨x.property, decide_eq_true fun i hi => extend_witness_padding x.val i hi⟩⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    have hzero : ∀ j : Fin width, n ≤ j.val → w.val j = false := of_decide_eq_true (Bool.and_eq_true_iff.mp w.property).2
    change (if hi : i.val < n then w.val ((⟨i.val, hi⟩ : Fin n).castLE h) else false) = w.val i
    split
    · exact congrArg w.val (Fin.ext rfl)
    · exact (hzero i (Nat.le_of_not_gt ‹¬ i.val < n›)).symm
  right_inv x := Subtype.ext (restrict_extend_witness h x.val)

theorem raw_parity_witness_count_of_read {word : List Bool} {q : CircuitQuery}
    (hq : readParityCircuit word = some q) :
    rawParityWitnessCount word = eventCount (Fin q.1 → Bool) (fun x => q.2.eval x = true) := by
  have h := (read_arity_nodes_le hq).1
  unfold rawParityWitnessCount
  simp only [rawParityWitness, hq, dite_eq_left h]
  rw [eventCount_card, eventCount_card]
  exact Nat.card_congr (circuit_witness_equiv h q.2)

theorem raw_parity_witness_count_invalid {word : List Bool} (h : readParityCircuit word = none) :
    rawParityWitnessCount word = 0 := by
  classical
  simp [rawParityWitnessCount, rawParityWitness, h, eventCount]

private theorem witness_event_count_sum {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    eventCount Ω P = ∑ w : Ω, indicator (P w) 1 := by
  classical
  unfold eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : P w <;> simp [indicator, hp]

/-- The standard odd-acceptance definition of the raw language uses a
single witness width for each input length and rejects all invalid codes. -/
theorem raw_parity_witness_parity (word : List Bool) :
    ((rawParityWitnessCount word % 2) == 1) = wordCircuitParity word := by
  cases h : readParityCircuit word with
  | none => simp [raw_parity_witness_count_invalid h, wordCircuitParity, h]
  | some q =>
    rw [raw_parity_witness_count_of_read h, witness_event_count_sum, wordCircuitParity, h]
    rfl

end NPOracle.BinaryResidue
