import Theoretical.Foundations.Scales.ColumnPairs
import Theoretical.Inverse.Forms.FactorScalar

/-! # Cancellation of a standard summand of a rational similarity -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

theorem zero_high {L : Square m} {Y : Block ℂ (m+n) k}
    (hc : c ≠ 0) (hl : Lᴴ*L = (c:ℂ) • (1 : Square m))
    (hy : (padRows n L)ᴴ*Y = 0) : highRows Y = 0 := by
  have hu : Lᴴ*((c:ℂ)⁻¹ • L) = 1 := by
    rw [mul_smul_comm,hl,inv_smul_smul₀ (by exact_mod_cast hc : (c:ℂ) ≠ 0)]
  rw [split_gram,high_pad,low_pad,conjTranspose_zero,Matrix.zero_mul,add_zero] at hy
  calc
    _ = ((c:ℂ)⁻¹ • L) * (Lᴴ * highRows Y) := by
      rw [← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]
    _ = _ := by rw [hy,Matrix.mul_zero]

theorem scale_cancel (hc : c ≠ 0) (hs : HasScale F c m) (ht : HasScale F c (m+n)) :
    HasScale F c n := by
  obtain ⟨L,hL,hl⟩ := hs
  obtain ⟨T,hT,ht⟩ := ht
  let A := T.submatrix id (Fin.castAdd n : Fin m → Fin (m+n))
  let B := T.submatrix id (Fin.natAdd m : Fin n → Fin (m+n))
  have hA : ∀ i j, F.admits (A i j) := fun i j => hT _ _
  have hB : ∀ i j, F.admits (B i j) := fun i j => hT _ _
  have he : Aᴴ*A = (padRows n L)ᴴ*padRows n L := by
    rw [split_gram (padRows n L),high_pad,low_pad,conjTranspose_zero,Matrix.zero_mul,
      add_zero,hl]
    exact column_gram ht _ (fun i j h => Fin.ext (congrArg (fun i : Fin (m+n) => i.val) h))
  obtain ⟨U,hU,hu⟩ := Alignment.align hA (fields_pad n hL) he
  have hi : U.valᴴ*U.val = 1 := U.property.1
  have hq : highRows (m := m) (n := n) (U.val*B) = 0 := by
    apply zero_high hc hl
    rw [← hu,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,hi,Matrix.one_mul]
    exact column_cross ht
  refine ⟨lowRows (m := m) (n := n) (U.val*B),fun _ _ => Coeff.product hU hB _ _,?_⟩
  have hg : (U.val*B)ᴴ*(U.val*B) = (c:ℂ) • (1 : Square n) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,hi,Matrix.one_mul]
    exact column_gram ht _ fun i j h => Fin.ext (by
      have hh := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hh
      omega)
  rw [split_gram,hq,conjTranspose_zero,Matrix.zero_mul,zero_add] at hg
  exact hg

theorem scale_mod (hc : 0 < c) (h : HasScale F c d) : HasScale F c (d % copies F) := by
  have hk := copies_pos F
  have hs : HasScale F c (copies F) :=
    length_block (F.rational_scalar c) (Complex.nonneg_iff.mpr ⟨by simpa using (show (0:ℝ) ≤ c by exact_mod_cast hc.le),by simp⟩)
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d < copies F
    · rwa [Nat.mod_eq_of_lt hd]
    have he : copies F + (d - copies F) = d := by omega
    have ht : HasScale F c (copies F + (d - copies F)) := he.symm ▸ h
    rw [Nat.mod_eq_sub_mod (le_of_not_gt hd)]
    exact ih _ (by omega : d - copies F < d) (scale_cancel hc.ne' hs ht)

end BoundaryDomains.Factor
