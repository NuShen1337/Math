import Theoretical.Hierarchy.Toda.TodaAdviceCheckModel
import Theoretical.Hierarchy.Toda.TodaBatchAdvice
import Theoretical.Hierarchy.Advice.RawParityAdvice

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BinaryIrreducible BatchAdvice RawParityWitnessVerifierTM OracleDecision

attribute [local irreducible] selectedParityFieldWidth parityConstraints parityTailWidth positions
  limit slots width parityRepeats

variable (A : PolynomialSATBatchDecision)

theorem row_size (n : Nat) : Fintype.card (Row A n) ≤ 2 ^ rowBits A n := by
  let h := selectedParityFieldWidth n
  let r := parityRepeats n h
  let c := A.coins.eval (limit n)
  let k := adviceTapeCount n (positions A n)
  have bound : k * positions A n + 1 ≤ 2 ^ (k * positions A n) := Nat.lt_two_pow_self
  simp only [Row,ParityRepeatTape,Coefficients,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,ZMod.card]
  rw [rowBits,pow_add]
  refine Nat.mul_le_mul ?_ bound
  change ((2^h)^n * (2^c)^r)^k ≤ 2 ^ (k * (n * h + r * c))
  rw [Nat.mul_comm k _,pow_mul,Nat.mul_comm n h,Nat.mul_comm r c,pow_add,pow_mul,pow_mul]

theorem evidence_size (n : Nat) : Fintype.card (Evidence A n) = 2 ^ evidenceBits A n := by
  simp only [Evidence,Transcript,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    evidenceBits,← pow_mul,← pow_add]
  congr 1
  ring

theorem advice_size (length : Nat) :
    Fintype.card (Advice A length) ≤ 2 ^ adviceBits A length := by
  unfold Advice
  rw [Fintype.card_pi,adviceBits,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => row_size A i.val

theorem proof_size (length : Nat) :
    Fintype.card (ProofTable A length) = 2 ^ proofBits A length := by
  unfold ProofTable
  rw [Fintype.card_pi,proofBits,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => evidence_size A i.val

theorem fields_exist : Nonempty (∀ n, FieldEncoding n) := by
  have h (n : Nat) : Nonempty (FieldEncoding n) := by
    obtain ⟨m,hm,hirr,_,_⟩ := selected_parity_field n
    let : Fact (Irreducible (monicCandidate _ m)) := ⟨hirr⟩
    obtain ⟨e,_,he,_⟩ := quotient_coordinates_exist m
    exact ⟨⟨m,hm,⟨hirr⟩,e,he⟩⟩
  exact ⟨fun n => Classical.choice (h n)⟩

private theorem field_unique (n : Nat) (f g : FieldEncoding n) : f = g := by
  obtain ⟨m,h,ir,e,he⟩ := f
  obtain ⟨m',h',ir',e',he'⟩ := g
  obtain rfl := Option.some.inj (h.symm.trans h')
  have eq : e = e' := Equiv.ext (fun x => (he x).trans (he' x).symm)
  subst e'
  rfl

variable (F : ∀ n, FieldEncoding n)

private theorem one_row (hA : Accurate A) (n : Nat) :
    @Certifies A n (F n).m (F n).irr (F n).e := by
  obtain ⟨m,hm,ir,e,he,cert⟩ := selected A hA n
  rw [field_unique n (F n) ⟨m,hm,ir,e,he⟩]
  exact cert

theorem joint_advice (hA : Accurate A) (length : Nat) :
    ∃ a : Advice A length, ∀ (w : ParityAdviceAddress length) b,
      (∃ p, verify A F a w b p = true) ↔ b = wordCircuitParity w.val := by
  classical
  have rows (i : LengthIndex length) := one_row A F hA i.val
  unfold Certifies at rows
  choose a valid using rows
  refine ⟨a,fun w b => ?_⟩
  let i := addressIndex w
  have right := valid i w.val.get b
  erw [List.ofFn_get] at right
  constructor
  · rintro ⟨p,hp⟩
    exact right.mp ⟨p i,hp⟩
  · intro h
    obtain ⟨z,hz⟩ := right.mpr h
    let p : ProofTable A length := Function.update (fun _ => default) i z
    refine ⟨p,?_⟩
    unfold verify
    dsimp only
    rw [show p (addressIndex w) = z from Function.update_self _ _ _]
    exact hz

/-- One collection of checker tapes tests every nonconflicting advice
table, every eligible target and both guesses at once. -/
theorem fixed_checker (hA : Accurate A) (length : Nat) :
    ∃ tapes : Fin (rounds A length) → ParityAdviceTape length,
      ∀ w : ParityAdviceAddress length, w.val.length ≤ length → ∀ b,
        Checked A F tapes w b ↔ b = wordCircuitParity w.val := by
  obtain ⟨tapes,sound,complete⟩ := raw_parity_fixed_tapes_bits length (adviceBits A length)
    (advice_size A length) (verify A F)
  obtain ⟨a,ha⟩ := joint_advice A F hA length
  have good : NoConflictingAnswers (verify A F a) := by
    intro w y z hy
    have yes := (ha w true).mp ⟨y,hy⟩
    apply Bool.eq_false_iff.mpr
    intro hz
    have no := (ha w false).mp ⟨z,hz⟩
    exact Bool.false_ne_true (no.trans yes.symm)
  have total (w : ParityAdviceAddress length) := (ha w _).mpr rfl
  refine ⟨tapes,fun w hw b => ⟨?_,?_⟩⟩
  · rintro ⟨a',consistent,certificate,paths⟩
    exact sound a' w b consistent certificate paths
  · rintro rfl
    exact ⟨a,good,total w,complete a w hw total⟩

theorem batch_checker (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ (F : ∀ n, FieldEncoding n) (length : Nat),
      ∃ tapes : Fin (rounds A length) → ParityAdviceTape length,
        ∀ w : ParityAdviceAddress length, w.val.length ≤ length → ∀ b,
          Checked A F tapes w b ↔ b = wordCircuitParity w.val := by
  obtain ⟨B,hB,_⟩ := parity_advice h
  exact ⟨B,hB,fun f => fixed_checker B f hB⟩

end NPOracle.TodaExistential.Timed.PaddedBatch
