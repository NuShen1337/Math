import Theoretical.Bounds.SchurBits.FractionBound
import Theoretical.Bounds.SchurBits.RealDeterminant
import Theoretical.Bounds.Schur.StageUpdate

/-! # Bit lengths of both coordinates of a bordered determinant ratio -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem coordinate_fractions {z : GaussianInt} {b : ℤ}
    (he : pack M i j = GaussianInt.toComplex z / (b:ℂ)) :
    M.1 i j = (z.re:ℚ) / (b:ℚ) ∧ M.2 i j = (z.im:ℚ) / (b:ℚ) := by
  rw [← Complex.ofReal_intCast] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [(pack_parts M i j).1,Complex.div_ofReal_re,(integer_parts z).1] at hr
  rw [(pack_parts M i j).2,Complex.div_ofReal_im,(integer_parts z).2] at hi
  exact ⟨by exact_mod_cast hr,by exact_mod_cast hi⟩

variable [Fintype V] {xs : List V}

theorem ratio_size (h : (pack M).IsHermitian) (hd : (principal (pack M) xs).det ≠ 0)
    {N : Data V} (he : pack N i j =
      (bordered (pack M) xs i j).det / (principal (pack M) xs).det) :
    width (N.1 i j) ≤ stateBits (Fintype.card V) (inputBits M) ∧
      width (N.2 i j) ≤ stateBits (Fintype.card V) (inputBits M) := by
  let n := Fintype.card V
  let L := inputBits M
  obtain ⟨hb,hv⟩ := clearing_ratio h hd i j
  obtain ⟨hr,hi⟩ := coordinate_fractions (he.trans hv)
  have hs := principal_size hd
  have hy := (component_bound (minor_norm M xs.get xs.get
    (by simpa using hs.trans (Nat.le_succ _)))).1
  have hz := component_bound (minor_norm M (i::xs).get (j::xs).get (by simpa using hs))
  have hd' : ((common M:ℤ) * ((integral M).submatrix xs.get xs.get).det.re).natAbs ≤
      2^(minorExp n L + clearExp n L) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add,mul_comm]
    exact Nat.mul_le_mul hy (common_bound M)
  have hm : (2:ℕ)^minorExp n L ≤ 2^(minorExp n L + clearExp n L) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  rw [hr,hi]
  exact ⟨padded_width hb (hz.1.trans hm) hd',padded_width hb (hz.2.trans hm) hd'⟩

end BoundaryDomains.Bounds.Schur
