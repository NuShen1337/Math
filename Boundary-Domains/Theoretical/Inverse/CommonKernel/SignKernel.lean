import Theoretical.Inverse.CommonKernel.SignReading
import Theoretical.Inverse.CommonKernel.ColumnLength

/-! # The terminal meets the sign test exactly when the polynomial vanishes on its root -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix ComplexOrder

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem tree_ortho (S : Wiring L) (F : Location L → Square D) (M : Wire L → Square D)
    (a : Probe L) (T : Square D) :
    (S.design.tree a).projection F M * T = 0 ↔ star ((S.design.tree a).column F M) * T = 0 := by
  let W := (S.design.tree a).column F M
  have hc := Finset.card_pos.mpr (show (S.design.tree a).keep.Nonempty from
    ⟨_,(S.design.tree a).mem⟩)
  have hne : ((S.design.tree a).keep.card:ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hc.ne')
  rw [Tree.projection,Matrix.smul_mul,smul_eq_zero,or_iff_right hne]
  change W*star W*T = 0 ↔ star W*T = 0
  constructor
  · intro h
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,star_eq_conjTranspose,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc W,← star_eq_conjTranspose W,h,Matrix.mul_zero]
  · intro h
    rw [Matrix.mul_assoc,h,Matrix.mul_zero]

variable [Fintype J] (C : Columns L D d)

theorem Columns.final_row (X : Table V d) (K : Block ℂ d D) (j : J) (c : Copy (L j)) :
    star (signed (minus c) (C.transport (anchor L) (endAt L j c))) * (C.lift X * K) =
      C.col (anchor L) * (signed (minus c) (Short.wordValue X (letters c)) * K) := by
  have ht : star (C.transport (anchor L) (endAt L j c)) * (C.lift X*K) =
      C.col (anchor L) * (Short.wordValue X (letters c)*K) := by
    rw [C.reversed,transport,bridge,Matrix.mul_one,Matrix.mul_assoc,endAt,
      ← Matrix.mul_assoc (C.col _)ᴴ,at_lift,run_end]
  cases minus c <;> simp [signed,ht]

theorem Columns.sign_zero (S : Wiring L) (X : Table V d) (K : Block ℂ d D) (j : J) :
    (S.design.tree (.inr (.inr j))).projection C.axis (C.reader X) * (C.lift X*K) = 0 ↔
      eval X (L j) * K = 0 := by
  have h₀ : star (C.axis (anchor L)) * (C.lift X*K) = 0 := by
    rw [axis,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc (C.col _)ᴴ,anchor,idle_lift,Matrix.zero_mul,
      Matrix.mul_zero]
  rw [tree_ortho,C.sign_column,star_add,star_sum,Matrix.add_mul,h₀,zero_add,Matrix.sum_mul,
    ← read_kernel,readSum,Matrix.sum_mul]
  simp only [C.final_row,← Matrix.mul_sum]
  constructor
  · intro h
    have he := congrArg ((C.col (anchor L))ᴴ * ·) h
    rwa [← Matrix.mul_assoc,C.norm,Matrix.one_mul,Matrix.mul_zero] at he
  · intro h
    rw [h,Matrix.mul_zero]

end BoundaryDomains.Common
