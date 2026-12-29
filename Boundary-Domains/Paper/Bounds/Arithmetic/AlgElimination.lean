import Paper.Bounds.Arithmetic.RealAlgField

/-! # Rank-exact elimination over the real algebraic numbers -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

theorem alg_row {a : ℂ} {v : Fin n → ℂ} (ha : RealAlg a) (hp : 0 ≤ a)
    (hv : ∀ i, RealAlg (v i)) :
    ∃ Z : Block ℂ 1 n, (∀ i j, RealAlg (Z i j)) ∧ Zᴴ*Z = a • vecMulVec v (star v) := by
  obtain ⟨x,hx,hs,he⟩ := ha.root hp
  let Z : Block ℂ 1 n := Matrix.of fun _ j => x*star (v j)
  refine ⟨Z,fun _ j => hx.mul (hv j).conj,?_⟩
  ext i j
  simp only [Z,Matrix.mul_apply,Finset.univ_unique,Finset.sum_singleton,of_apply,
    conjTranspose_apply,star_mul,star_star,hs,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Pi.star_apply]
  rw [← he]
  ring

theorem alg_factor (ha : H.PosSemidef) (hf : ∀ i j, RealAlg (H i j)) :
    ∃ Y : Block ℂ H.rank n, (∀ i j, RealAlg (Y i j)) ∧ Yᴴ*Y = H := by
  induction H using (measure fun A : Square n => A.rank).wf.induction with
  | h A ih =>
  by_cases h : A = 0
  · subst A
    exact ⟨0,fun _ _ => RealAlg.rational Coeff.rational.zero,by simp⟩
  obtain ⟨i,hi⟩ := pivot_index ha h
  let a := (A i i)⁻¹
  let v := A.col i
  let T := a • vecMulVec v (star v)
  let B := A - T
  obtain ⟨hb,hc,hr⟩ := pivot_split ha hi
  have hlt : B.rank < A.rank := pivot_drop hb hi hc hr
  have he : A = B + T := (sub_add_cancel A T).symm
  have hf' : ∀ j l, RealAlg (B j l) := fun j l =>
    (hf j l).sub ((hf i i).inv.mul ((hf j i).mul (hf l i).conj))
  obtain ⟨X,hX,hg⟩ := ih B hlt hb hf'
  obtain ⟨Z,hZ,hz⟩ := alg_row (v := v) (hf i i).inv (inv_nonneg.mpr hi.le) (fun j => hf j i)
  obtain ⟨Y,hY,hy⟩ := stack_algebraic hX hZ
  have he' : Yᴴ*Y = A := by rw [hy,hg,hz];exact he.symm
  have hle : A.rank ≤ B.rank+1 := by
    have hh := rank_mul_le_right Yᴴ Y
    rw [he'] at hh
    exact hh.trans (by simpa using Y.rank_le_card_height)
  rw [show A.rank = B.rank+1 by omega]
  exact ⟨Y,hY,he'⟩

theorem alg_frame (ha : IsProjection H) (hf : ∀ i j, RealAlg (H i j)) :
    ∃ X : Block ℂ n H.rank, (∀ i j, RealAlg (X i j)) ∧ Xᴴ*X = 1 ∧ X*Xᴴ = H := by
  obtain ⟨Y,hY,he⟩ := alg_factor ha.positive hf
  have hr : Y.rank = H.rank := by rw [← rank_conjTranspose_mul_self,he]
  refine ⟨Yᴴ,fun i j => (hY j i).conj,?_,?_⟩
  · rw [conjTranspose_conjTranspose]
    exact coisometry hr (by rwa [he])
  · rwa [conjTranspose_conjTranspose]

end BoundaryDomains.Bounds.Spectral
