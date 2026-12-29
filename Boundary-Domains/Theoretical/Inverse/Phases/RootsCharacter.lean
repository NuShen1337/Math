import Statement.Inverse.Phases.PeriodData

/-! # Characters of the finite field with a prescribed value on the central element -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

theorem complex_unit {z : ℂ} (hz : ‖z‖ = 1) : z ∈ unitary ℂ := by
  have h : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  exact ⟨(mul_comm _ _).trans h,h⟩

theorem faithful_character (K : Type) [Field K] [Fintype K] :
    ∃ χ : Kˣ →* ℂ, Function.Injective χ ∧ ∀ w, χ w ∈ unitary ℂ := by
  let n := Nat.card Kˣ
  have hn : NeZero n := ⟨(Nat.card_pos (α := Kˣ)).ne'⟩
  let e : Kˣ ≃* rootsOfUnity n ℂ := mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity n).symm
  let χ := (Units.coeHom ℂ).comp ((rootsOfUnity n ℂ).subtype.comp e.toMonoidHom)
  refine ⟨χ,fun _ _ h => e.injective (rootsOfUnity.coe_injective h),fun w => ?_⟩
  apply complex_unit
  apply Complex.norm_eq_one_of_pow_eq_one _ hn.out
  exact congrArg Units.val (show (e w).val ^ n = 1 from (e w).property)

theorem character_at [Fintype K] (w : Kˣ) (hw : orderOf w = m)
    (hk : Nat.Coprime m k) (ξ : unitary ℂ) (hξ : ξ^m = 1) :
    ∃ χ : Kˣ →* unitary ℂ, χ (w^k) = ξ := by
  obtain ⟨φ,hφ,hu⟩ := faithful_character K
  have he : orderOf (φ (w^k)) = m := by
    rw [orderOf_injective φ hφ,(show Nat.Coprime (orderOf w) k by rwa [hw]).orderOf_pow,hw]
  have : NeZero m := ⟨(hw ▸ orderOf_pos w : 0 < m).ne'⟩
  have hp : IsPrimitiveRoot (φ (w^k)) m := he ▸ IsPrimitiveRoot.orderOf _
  have h₀ : ξ.val ^ m = 1 := congrArg Subtype.val hξ
  obtain ⟨i,_,hi⟩ := hp.eq_pow_of_pow_eq_one h₀
  exact ⟨(powMonoidHom i).comp (φ.codRestrict (unitary ℂ) hu),Subtype.ext hi⟩

end BoundaryDomains.Phase
