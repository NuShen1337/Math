import Theoretical.Bounds.Smith.SmithFactors
import Mathlib.Data.Rat.Lemmas

/-! # Minimality of the matrix denominator detects a unit pivot -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem reduced_matrix (T : Block ℚ d d) (hp : p.Prime) (hd : p ∣ T.den) :
    ¬ ∀ i j, (p:ℤ) ∣ T.num i j := by
  intro h
  obtain ⟨b,hb⟩ := hd
  have hn : b ≠ 0 := fun he => T.den_ne_zero (by rw [hb,he,mul_zero])
  have hle : T.den ∣ b := by
    apply Matrix.den_dvd_iff.mpr
    intro i j
    obtain ⟨a,ha⟩ := h i j
    have ht : T i j = Rat.divInt a b := by
      rw [← T.num_div_den i j,ha,hb,Rat.divInt_eq_div]
      push_cast
      have h₀ := hp.pos
      field_simp
    rw [ht,← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _
  have hlt : b < T.den := by
    rw [hb]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hn)
  exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hle)

theorem unit_pivot (D : Factors T.num r) (hp : p.Prime) (hd : p ∣ T.den) :
    ∃ i, (D.pivot i).natAbs.factorization p = 0 := by
  by_contra! h
  apply reduced_matrix T hp hd
  intro i j
  conv_rhs => rw [← D.recover]
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  rw [Matrix.mul_diagonal]
  have hd' := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr (D.nonzero k))).mpr
    (Nat.one_le_iff_ne_zero.mpr (h k))
  have he : (p:ℤ) ∣ D.pivot k := by
    simpa using (Int.natCast_dvd_natCast.mpr hd')
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _

end BoundaryDomains.Bounds.LocalIndex
