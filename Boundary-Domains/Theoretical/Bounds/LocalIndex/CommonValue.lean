import Statement.Bounds.LocalIndex.LatticeData

/-! # The congruence on one input coordinate after removing its unit factor -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem int_value (a : ℤ) : (a:ℤ_[p]).valuation = a.natAbs.factorization p := by
  rw [Nat.factorization_def _ (Fact.out : p.Prime)]
  apply Nat.cast_injective (R := ℤ)
  rw [← PadicInt.valuation_coe,PadicInt.coe_intCast,Padic.valuation_intCast]
  rfl

theorem nat_value (b : ℕ) : (b:ℤ_[p]).valuation = b.factorization p := by
  rw [Nat.factorization_def _ (Fact.out : p.Prime)]
  apply Nat.cast_injective (R := ℤ)
  rw [← PadicInt.valuation_coe,PadicInt.coe_natCast,Padic.valuation_natCast]

theorem divides_value {b x : ℤ_[p]} (hb : b ≠ 0) (hx : x ≠ 0) :
    b ∣ x ↔ b.valuation ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx b.valuation,
    Ideal.mem_span_singleton]
  conv_lhs => lhs; rw [PadicInt.unitCoeff_spec hb]
  constructor
  · exact fun h => (dvd_mul_left _ _).trans h
  · intro h
    have h₁ := mul_dvd_mul ((PadicInt.unitCoeff hb).isUnit.dvd : _ ∣ (1 : ℤ_[p])) (dvd_refl ((p:ℤ_[p])^b.valuation))
    exact h₁.trans (by rw [one_mul]; exact h)

theorem residue_zero (x : ℤ_[p]) (n : ℕ) :
    PadicInt.toZModPow n x = 0 ↔ (p:ℤ_[p])^n ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

theorem one_congruence {a : ℤ} {b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℤ_[p]) :
    PadicInt.toZModPow (b.factorization p-a.natAbs.factorization p) x = 0 ↔
      (b:ℤ_[p]) ∣ (a:ℤ_[p]) * x := by
  by_cases hx : x = 0
  · simp [hx]
  have ha' : (a:ℤ_[p]) ≠ 0 := by exact_mod_cast ha
  have hb' : (b:ℤ_[p]) ≠ 0 := by exact_mod_cast hb
  rw [residue_zero,divides_value hb' (mul_ne_zero ha' hx),
    PadicInt.valuation_mul ha' hx,nat_value,int_value,← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  omega

end BoundaryDomains.Bounds.LocalIndex
