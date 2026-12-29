import Theoretical.Bounds.LocalIndex.CommonValue

/-! # The original rational action and its cleared integer matrix give the same test -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem cleared_entry (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] (i j : Fin d) :
    (applyZ p T.num i j : ℚ_[p]) = (T.den:ℚ_[p]) * (T i j:ℚ_[p]) := by
  have ht : (T.num i j : ℚ) = (T i j) * T.den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr T.den_ne_zero)).mp (T.num_div_den i j)
  change (((T.num i j : ℤ_[p]) : ℚ_[p])) = _
  rw [PadicInt.coe_intCast,mul_comm]
  exact_mod_cast ht

theorem clear_action (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] (x : Fin d → ℤ_[p]) (i : Fin d) :
    (((applyZ p T.num *ᵥ x) i : ℤ_[p]) : ℚ_[p]) = (T.den:ℚ_[p]) * readQ T p x i := by
  change ((∑ j, applyZ p T.num i j * x j : ℤ_[p]) : ℚ_[p]) =
    (T.den:ℚ_[p]) * (∑ j, (T i j:ℚ_[p]) * (x j:ℚ_[p]))
  rw [Finset.mul_sum,PadicInt.coe_sum]
  exact sum_congr rfl fun j _ => by rw [PadicInt.coe_mul,cleared_entry,mul_assoc]

theorem input_iff (T : Block ℚ d d) (p : ℕ) [Fact p.Prime] (x : Fin d → ℤ_[p]) :
    x ∈ inputs T p ↔ ∀ i, (T.den:ℤ_[p]) ∣ (applyZ p T.num *ᵥ x) i := by
  constructor
  · rintro ⟨y,hy⟩ i
    refine ⟨y i,Subtype.ext ?_⟩
    rw [clear_action,hy,PadicInt.coe_mul,PadicInt.coe_natCast]
  · intro h
    choose y hy using h
    refine ⟨y,fun i => ?_⟩
    have ht := clear_action T p x i
    rw [hy,PadicInt.coe_mul,PadicInt.coe_natCast] at ht
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr T.den_ne_zero) ht.symm

end BoundaryDomains.Bounds.LocalIndex
