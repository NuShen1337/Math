import Statement.Bounds.RankPatterns.TupleData
import Theoretical.Foundations.Coefficients.ColumnSupport

/-! # Select an arbitrary smaller rank over the input field -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

theorem independent_slice (ha : IsProjection A) (hf : ∀ i j, F.admits (A i j))
    (hn : n ≤ A.rank) :
    ∃ U : Block ℂ d n, (∀ i j, F.admits (U i j)) ∧ A * U = U ∧ LinearIndependent ℂ U.col := by
  obtain ⟨ι,f,hf',hs,hl⟩ := exists_linearIndependent' ℂ A.col
  let _ : Fintype ι := Fintype.ofInjective f hf'
  let B := A.submatrix id f
  have hu := gram_unit B hl
  have hsp : B.mulVecLin.range = A.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact hs
  have he := projection_from_cols ha B hu hsp
  have hcard : n ≤ Fintype.card ι := by rwa [← columnProjection_rank B hu,he]
  let e : Fin n ↪ ι := (Fin.castLEEmb hcard).trans (Fintype.equivFin ι).symm.toEmbedding
  let U := A.submatrix id (f ∘ e)
  refine ⟨U,fun i j => hf i (f (e j)),?_,hl.comp e e.injective⟩
  ext i j
  change (A*A) i (f (e j)) = A i (f (e j))
  rw [ha.idem]

theorem select_rank (ha : IsProjection A) (hf : ∀ i j, F.admits (A i j))
    (hn : n ≤ A.rank) :
    ∃ B : Square d, IsProjection B ∧ (∀ i j, F.admits (B i j)) ∧
      B.rank = n ∧ A * B = B ∧ B * A = B := by
  obtain ⟨U,hU,hu,hl⟩ := independent_slice ha hf hn
  have h := gram_unit U hl
  have hb := columnProjection_proj U h
  have he : A * columnProjection U = columnProjection U := by
    rw [columnProjection,← Matrix.mul_assoc,← Matrix.mul_assoc,hu]
  refine ⟨columnProjection U,hb,Coeff.projected hU,?_,he,?_⟩
  · rw [columnProjection_rank U h,Fintype.card_fin]
  · have hr := congrArg Matrix.conjTranspose he
    rwa [conjTranspose_mul,hb.hermitian,ha.hermitian] at hr

end BoundaryDomains.Bounds.Patterns
