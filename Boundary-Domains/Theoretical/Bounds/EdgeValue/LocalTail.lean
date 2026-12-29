import Theoretical.Bounds.EdgeValue.LocalSubring

/-! # The pseudodeterminant belongs to the same localization -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem tail_local (h : localized p P) :
    ∃ x : ℝ, localAt p x ∧ tailValue P = x := by
  obtain ⟨R,hr⟩ := local_subring p
  apply (hr _).mp
  exact R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _)
    (local_charpoly R (fun i j => (hr _).mpr (h i j)) _)

theorem charge_unique {z : ℚ} (he : tailValue P = z) (p : ℕ) :
    determinantFee p P = charge p d z := by
  unfold determinantFee
  have ht : {h | ∃ q : ℚ, tailValue P = q ∧ h = charge p d q} = {charge p d z} := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hz : z=q := Rat.cast_injective (he.symm.trans hq)
      simp [hz]
    · rintro (rfl : x = _)
      exact ⟨z,he,rfl⟩
  rw [ht,csInf_singleton]

end BoundaryDomains.Bounds.Capacity
