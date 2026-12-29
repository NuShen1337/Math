import Statement.Inverse.Phases.PeriodData

/-! # The extension degree and the order of the field element -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

theorem period_unit (hc : Nat.Coprime p m) :
    period p m = orderOf (ZMod.unitOfCoprime p hc) := by
  rw [← orderOf_units]
  rfl

theorem period_totient (hc : Nat.Coprime p m) : period p m ∣ m.totient := by
  rw [period_unit hc,orderOf_dvd_iff_pow_eq_one]
  exact ZMod.pow_totient _

theorem period_pos (hc : Nat.Coprime p m) (hm : 0 < m) : 0 < period p m := by
  exact Nat.pos_of_dvd_of_pos (period_totient hc) (Nat.totient_pos.mpr hm)

theorem period_le (hc : Nat.Coprime p m) (hm : 0 < m) : period p m ≤ m := by
  exact (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (period_totient hc)).trans (Nat.totient_le m)

theorem period_congruence (hp : 0 < p) (m : ℕ) : m ∣ size p m - 1 := by
  have h : 0 < size p m := pow_pos hp _
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub h,Nat.cast_one,sub_eq_zero,size,Nat.cast_pow]
  exact pow_orderOf_eq_one _

theorem period_element (K : Type) [Field K] [Finite K] (hp : 0 < p)
    (hq : Nat.card K = size p m) :
    ∃ w : Kˣ, orderOf w = m := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hd : m ∣ orderOf g := by
    rw [hg,Nat.card_units,hq]
    exact period_congruence hp m
  exact ⟨_,orderOf_pow_orderOf_div (orderOf_pos g).ne' hd⟩

theorem short_field [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K),
      Nat.card K = size p m ∧ ∃ w : Kˣ, orderOf w = m := by
  let K := GaloisField p (period p m)
  let : Fintype K := Fintype.ofFinite K
  have hq : Nat.card K = size p m := GaloisField.card p _ (period_pos hc hm).ne'
  exact ⟨K,inferInstance,inferInstance,inferInstance,hq,period_element K
    (Fact.out (p := p.Prime) : p.Prime).pos hq⟩

end BoundaryDomains.Phase
