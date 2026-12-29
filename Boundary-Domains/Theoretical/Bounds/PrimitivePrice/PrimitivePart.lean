import Theoretical.Bounds.HeightExamples.RawHeight

/-! # Clearing rational coefficients and taking the primitive part with positive leading coefficient -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Polynomial
open scoped Classical

theorem primitive_part {q : ℚ[X]} (hq : q.Monic) :
    ∃ p : ℤ[X], p.IsPrimitive ∧ p.map (Int.castRingHom ℚ) = C (p.leadingCoeff:ℚ) * q := by
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have hb' : (b:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb)
  have hP : P.map (Int.castRingHom ℚ) = C (b:ℚ) * q := by
    rw [C_mul',Int.cast_smul_eq_zsmul ℚ]
    exact h
  have h₁ : C (P.content:ℚ) * P.primPart.map (Int.castRingHom ℚ) = C (b:ℚ) * q := by
    conv_rhs => rw [← hP,P.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C]
    rfl
  have h₂ : (P.content:ℚ) * (P.primPart.leadingCoeff:ℚ) = (b:ℚ) := by
    have ht := congrArg leadingCoeff h₁
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,leadingCoeff_C,hq.leadingCoeff,mul_one,
      leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)] at ht
    exact ht
  have hc : (P.content:ℚ) ≠ 0 := fun ht => hb' (by rw [← h₂,ht,zero_mul])
  refine ⟨P.primPart,P.isPrimitive_primPart,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hc)
  rw [h₁,← mul_assoc,← C_mul,h₂]

theorem positive_primitive {q : ℚ[X]} (hq : q.Monic) :
    ∃ (p : ℤ[X]) (c : ℕ), 0 < c ∧ p.IsPrimitive ∧
      p.map (Int.castRingHom ℚ) = C (c:ℚ) * q := by
  obtain ⟨p,hp,he⟩ := primitive_part hq
  have hn : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
  have hc : 0 < p.leadingCoeff.natAbs := Int.natAbs_pos.mpr hn
  rcases le_total 0 p.leadingCoeff with h|h
  · refine ⟨p,_,hc,hp,?_⟩
    rw [he,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
  · refine ⟨-p,_,hc,?_,?_⟩
    · intro a ha
      exact hp a (dvd_neg.mp ha)
    rw [Polynomial.map_neg,he,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,
      Int.cast_neg,map_neg,neg_mul]

end BoundaryDomains.Bounds.LogPotential
