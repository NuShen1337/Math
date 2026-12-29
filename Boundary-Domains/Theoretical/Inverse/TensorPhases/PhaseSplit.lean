import Statement.Inverse.Phases.RealizationData

/-! # Splitting a root of unity across two coprime periods -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

theorem split_phase (hc : Nat.Coprime m n) (ξ : unitary ℂ) (hξ : ξ^(m*n) = 1) :
    ∃ x y : unitary ℂ, x^m = 1 ∧ y^n = 1 ∧ x*y = ξ := by
  let a := Nat.gcdA m n
  let b := Nat.gcdB m n
  have he : (m:ℤ)*a + (n:ℤ)*b = 1 := by
    rw [show (m:ℤ)*a + (n:ℤ)*b = _ from (Nat.gcd_eq_gcd_ab m n).symm,hc.gcd_eq_one]
    rfl
  refine ⟨(ξ^n)^b,(ξ^m)^a,?_,?_,?_⟩
  · rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,← pow_mul,mul_comm n,hξ,
      one_zpow]
  · rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,← pow_mul,hξ,one_zpow]
  · rw [← zpow_natCast,← zpow_natCast ξ m,← zpow_mul,← zpow_mul,← zpow_add,add_comm,he,zpow_one]

end BoundaryDomains.Phase
