import Theoretical.Hierarchy.Toda.TodaSourceBlocks

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Source

open RawSATBatch BinaryResidue BitOracleTime Function

attribute [local irreducible] proofBits adviceBits wordParityQueryLengthBound cap

variable (S : Source) (A : PolynomialSATBatchDecision) (F : ∀ m, FieldEncoding m)
  {L : List Bool → Prop}

theorem both (hS : S.Reduces L) (hA : Accurate A) : S.CertifiesBoth A F L := by
  intro n
  obtain ⟨s,hs⟩ := S.simultaneous hS n
  obtain ⟨a,ha⟩ := joint_advice A F hA (S.cap n)
  obtain ⟨t,ht⟩ := Decode.pair_onto (S.seeds_onto n) (Decode.advice_onto A (S.cap n)) (s,a)
  refine ⟨t,fun x b => ?_⟩
  unfold direct
  simp only [ht]
  refine Iff.trans (direct_iff (n := n) (k := proofBits A (S.cap n)) _
    (fun i => S.reply x (s i)) (fun i z => ?_) b) ?_
  · let w := Layout.target (S.ask x (s i))
    exact ((Decode.certificates_onto A (S.cap n)).exists
      (p := fun p => verify A F a w z p = true)).symm.trans (ha w z)
  · exact iff_of_eq (congrArg (fun d => b = d) (hs x))

variable {A} (D : Layout A)

theorem checked_both (hS : S.Reduces L) (hA : Accurate A) : S.CheckedBoth D F L := by
  intro n
  obtain ⟨s,hs⟩ := S.simultaneous hS n
  obtain ⟨a,ha⟩ := D.correct F hA (S.cap n)
  obtain ⟨t,ht⟩ := Decode.pair_onto (S.seeds_onto n) (Decode.bits_onto (D.size.eval (S.cap n))) (s,a)
  refine ⟨t,fun x b => ?_⟩
  have forward (c : Bool) :
      (∃ u, ∀ v, S.checked D F t x c u v = true) ↔ c = characteristic L (List.ofFn x) := by
    unfold checked
    simp only [ht]
    exact (checked_iff (n := n) (k := D.size.eval (S.cap n))
      (fun i => D.test F a (S.ask x (s i))) (fun i => S.reply x (s i))
      (fun i z => (ha (S.ask x (s i)) z).1) c).trans (iff_of_eq (congrArg (fun d => c = d) (hs x)))
  have flip (x y : Bool) : (!x) ≠ y ↔ x = y := by cases x <;> cases y <;> decide
  refine ⟨forward b,?_⟩
  simpa only [not_exists,not_forall,Bool.not_eq_true,flip] using not_congr (forward (!b))

theorem guesses_poly {f : Nat → Nat} (hf : Poly f) : Poly (S.guessBits f) :=
  polynomial_copies.mul ((Poly.const 1).add (hf.comp S.polynomial_cap))

theorem direct_poly (B : PolynomialSATBatchDecision) :
    Poly (S.directBits B) ∧ Poly (S.guessBits (proofBits B)) :=
  ⟨S.polynomial_seeds.add ((Poly.advice B).comp S.polynomial_cap),
    S.guesses_poly (Poly.certificates B)⟩

theorem checked_poly : Poly (S.checkedBits D) ∧ Poly (S.guessBits D.size.eval) ∧
    Poly (S.refuteBits D) :=
  ⟨S.polynomial_seeds.add (S.polynomial_cap.eval D.size),
    S.guesses_poly (Poly.arg.eval D.size), polynomial_copies.mul (S.polynomial_cap.eval D.size)⟩

theorem batch_ph_certificates (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (B : PolynomialSATBatchDecision) (layout : Layout B), Accurate B ∧
      ∀ K, InPH K → ∃ R : Source, R.Reduces K ∧
        (Poly (R.directBits B) ∧ Poly (R.guessBits (proofBits B))) ∧
        (Poly (R.checkedBits layout) ∧ Poly (R.guessBits layout.size.eval) ∧
          Poly (R.refuteBits layout)) ∧
        ∀ fields, R.CertifiesBoth B fields K ∧ R.CheckedBoth layout fields K := by
  obtain ⟨B,hB,_⟩ := parity_advice h
  obtain ⟨layout⟩ := layout_exists B
  refine ⟨B,layout,hB,fun K hK => ?_⟩
  obtain ⟨R,hR⟩ := of_ph hK
  exact ⟨R,hR,R.direct_poly B,R.checked_poly layout,fun f =>
    ⟨R.both B f hR hB,R.checked_both f layout hR hB⟩⟩

end NPOracle.TodaExistential.Timed.PaddedBatch.Source
