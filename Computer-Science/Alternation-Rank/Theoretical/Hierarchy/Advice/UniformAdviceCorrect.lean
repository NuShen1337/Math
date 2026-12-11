import Theoretical.Hierarchy.Advice.UniformAdviceModel
import Theoretical.Hierarchy.Advice.UniformParityLine
import Theoretical.Hierarchy.Toda.TodaBatchAdvice
import Theoretical.Hierarchy.Toda.TodaDecode

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform

open RawSATBatch BinaryResidue BitEmit BatchAdvice RawParityWitnessVerifierTM
  LocalArithmetization BinaryIrreducible BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

variable {h : Nat} {m : Coefficients h} [Fact (Irreducible (monicCandidate h m))]

private theorem line_one (hh : 0 < h) (e : Coefficients h ≃ Residue m)
    (he : ∀ u, e u = quotientValue m u) {d : Nat}
    (nodes values : Fin (d+1) → Coefficients h) :
    (sampleInterpolation (e ∘ nodes) (e ∘ values)).eval 0 = 1 ↔
      equalCodes (interpolateValue m nodes values (fun _ => 0)) (oneCoeffs h) = true := by
  have hcode (x y : Coefficients h) : equalCodes x y = true ↔ x = y := by
    simp [equalCodes,List.all_eq_true,funext_iff]
  rw [hcode,← (quotient_value_bijective m).injective.eq_iff,quotient_interpolate_value hh,
    quotient_zero,quotient_one hh]
  simp only [Function.comp_def,he]

private theorem point (hh : 0 < h) (e : Coefficients h ≃ Residue m)
    (he : ∀ u, e u = quotientValue m u) {n : Nat} (x : Transcript n)
    (d : Fin n → Coefficients h) (t : Coefficients h) (i : Fin n) :
    e.symm (bit (x i) + e t * e (d i)) = affinePointCode m x t d i := by
  rw [← affine_point_semantics m hh e he x t d i,e.symm_apply_apply]

variable (A : PolynomialSATBatchDecision)

private theorem congr_check {w t q : Nat} {u v : Fin t → Fin q → BooleanCircuit w}
    {f g : Fin t → Transcript q → Bool} {k : Nat} {b : Bool} {mask : Fin t → Transcript q}
    {assign : Fin t → Fin q → Transcript w} (hq : ∀ i j, u i j = v i j)
    (hf : ∀ i a, f i a = g i a) :
    checkSATCertificates u f k b mask assign = checkSATCertificates v g k b mask assign := by
  rw [funext (fun i => funext (hq i)), funext (fun i => funext (hf i))]

attribute [local irreducible] degreeBound selectedParityFieldWidth parityErrorDenominator
  amplificationCopies slots width limit adviceTapeCount
theorem agrees (n : Nat) [Fact (Irreducible (monicCandidate (arity n) (UniformLine.modulus n)))]
    (e : Coefficients (arity n) ≃ Residue (UniformLine.modulus n))
    (he : ∀ u, e u = quotientValue (UniformLine.modulus n) u)
    (x : Transcript n) (row : Row A n) (guess : Bool) (ev : Evidence A n) :
    checkRow A n (UniformLine.modulus n) e row x guess ev = check A n x row guess ev := by
  have hh : 0 < arity n := by rw [arity,selectedParityFieldWidth]; exact width_pos _ _
  dsimp only [checkRow,check]
  apply congr_check
  · intro j k
    simp only [affineBatchQueries,pointSATQueries,Function.comp_def,point hh e he]
    rfl
  · intro j bits
    apply Bool.eq_iff_iff.mpr
    simp only [affineBatchOut,recoverFromLine,pointSATResponse,Function.comp_def,point hh e he,
      decide_eq_true_eq]
    exact line_one hh e he (selectedParityNodes n) (samples A n x (row.1 j) bits)

theorem correct (n : Nat) (selected : SelectedAdvice A n) :
    ∃ row, ∀ (x : Transcript n) guess,
      (∃ ev, verifyBits A n x row guess ev = true) ↔ guess = wordCircuitParity (List.ofFn x) := by
  obtain ⟨p,hp,irr,e,he,row,cert⟩ := selected
  have eq := Option.some.inj (hp.symm.trans (UniformLine.found n))
  subst p
  obtain ⟨bits,hbits⟩ := Decode.row_onto A n row
  refine ⟨bits,fun x g => ?_⟩
  rw [← cert x g]
  simp only [verifyBits,hbits,agrees A n e he]
  constructor
  · rintro ⟨ev,v⟩
    exact ⟨_,v⟩
  · rintro ⟨p,h⟩
    obtain ⟨ev,rfl⟩ := Decode.evidence_onto A n p
    exact ⟨ev,h⟩

end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform
