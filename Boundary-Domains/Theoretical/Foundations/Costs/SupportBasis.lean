import Theoretical.Foundations.Tables.Compactness

/-! # Choosing an orthonormal coordinate space on the support -/

noncomputable section
namespace BoundaryDomains

open Matrix Module
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m : ℕ}

/-- Every subspace has a column-isometric coordinate system. The formula
also works for the zero subspace and the empty list of columns. -/
theorem subspace_columns (U : Submodule K (EuclideanSpace K (Fin d))) :
    ∃ Z : Block K d (finrank K U), Zᴴ * Z = 1 ∧
      (∀ i, WithLp.toLp 2 (Z.col i) ∈ U) ∧
      ∀ x : Fin d → K, WithLp.toLp 2 x ∈ U → ∃ c, Z *ᵥ c = x := by
  let b := stdOrthonormalBasis K U
  let Z : Block K d (finrank K U) := Matrix.of fun k i => (b i).val k
  refine ⟨Z, ?_, fun i => (b i).property, ?_⟩
  · ext i j
    rw [Matrix.one_apply,← b.inner_eq_ite i j]
    change _ = inner K (b i).val (b j).val
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  · intro x hx
    let u : U := ⟨WithLp.toLp 2 x,hx⟩
    refine ⟨(b.repr u).ofLp, ?_⟩
    have he := congrArg (fun z : U => z.val.ofLp) (b.sum_repr u)
    simp only [Submodule.coe_sum,Submodule.coe_smul,WithLp.ofLp_sum,WithLp.ofLp_smul] at he
    funext k
    have hk := congrFun he k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hk

theorem IsProjection.basis {P : Block K d d} (hp : IsProjection P) :
    ∃ Z : Block K d P.rank, Zᴴ * Z = 1 ∧ Z * Zᴴ = P := by
  let U := P.mulVecLin.range.comap (WithLp.linearEquiv 2 K (Fin d → K)).toLinearMap
  obtain ⟨A,ha,hm,hc⟩ := subspace_columns U
  have hl : P * A = A := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec,mulVec_single_one]
    have hi : A.col i ∈ P.mulVecLin.range := hm i
    obtain ⟨x,hx⟩ := hi
    rw [mulVecLin_apply] at hx
    rw [← hx,mulVec_mulVec,hp.idem]
  have hr : A * Aᴴ * P = P := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    have hi : P *ᵥ Pi.single i 1 ∈ P.mulVecLin.range := ⟨_,rfl⟩
    obtain ⟨c,hx⟩ := hc _ (show WithLp.toLp 2 (P *ᵥ Pi.single i 1) ∈ U from hi)
    rw [← hx, mulVec_mulVec, Matrix.mul_assoc,ha,Matrix.mul_one]
  have hs := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul,hp.hermitian] at hs
  rw [Matrix.mul_assoc,hs] at hr
  have he : finrank K U = P.rank := by
    have ht := hp.trace_eq_rank
    rw [← hr,trace_mul_comm,ha,trace_one,Fintype.card_fin,hr] at ht
    exact Nat.cast_injective (R := K) ht
  exact he ▸ (show ∃ Z : Block K d (finrank K U), Zᴴ * Z = 1 ∧ Z * Zᴴ = P from ⟨A,ha,hr⟩)

end BoundaryDomains
