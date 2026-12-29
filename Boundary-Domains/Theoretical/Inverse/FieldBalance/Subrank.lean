import Theoretical.Inverse.Balance.Trim
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Trimming a projection by choosing columns over its field -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem take_field_rank {P : Square d} (hp : IsProjection P) (hf : Entries F P)
    (h : m ≤ P.rank) :
    ∃ Q : Square d, IsProjection Q ∧ P*Q = Q ∧ Q.rank = m ∧ Entries F Q := by
  obtain ⟨ι,a,hi,hsp,hli⟩ := exists_linearIndependent' ℂ P.col
  let : Fintype ι := Fintype.ofInjective a hi
  let B := P.submatrix id a
  have hb := gram_unit B hli
  have hr : B.mulVecLin.range = P.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact hsp
  have he := columnProjection_rank B hb
  rw [projection_from_cols hp B hb hr] at he
  let e : Fin m → ι := fun i => (Fintype.equivFin ι).symm (Fin.castLE (h.trans_eq he) i)
  have hi' : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card ι) => x.val) ((Fintype.equivFin ι).symm.injective hij))
  let C := P.submatrix id (a ∘ e)
  have hu := gram_unit C (hli.comp e hi')
  have hc : P*C=C := by
    ext i j
    exact congrArg (fun X => X i (a (e j))) hp.idem
  have hf' : Entries F C := fun i j => hf i (a (e j))
  refine ⟨_,columnProjection_proj C hu,?_,(columnProjection_rank C hu).trans (Fintype.card_fin m),
    Coeff.projected hf'⟩
  rw [columnProjection,← Matrix.mul_assoc,← Matrix.mul_assoc,hc]

end BoundaryDomains.Compiler
