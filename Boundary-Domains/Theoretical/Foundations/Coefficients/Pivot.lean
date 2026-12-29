import Theoretical.Foundations.Coefficients.PolarRank

/-! # A rank-one pivot over a field closed under conjugation -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem pivot_index (ha : A.PosSemidef) (hn : A ≠ 0) : ∃ i, 0 < A i i := by
  by_contra! hz
  apply hn
  ext i j
  have hj : A j j = 0 := (eq_of_le_of_not_lt ha.diag_nonneg (hz j)).symm
  have he := ha.dotProduct_mulVec_zero_iff (x := Pi.single j 1)
  rw [Pi.star_single,star_one,mulVec_single_one,single_dotProduct,one_mul,col_apply] at he
  exact congrFun (he.mp hj) i

theorem pivot_split (ha : A.PosSemidef) {i : Fin d} (hi : 0 < A i i) :
    let v := A.col i
    let B := A - (A i i)⁻¹ • vecMulVec v (star v)
    B.PosSemidef ∧ B.col i = 0 ∧ B.mulVecLin.range ≤ A.mulVecLin.range := by
  let a := A i i
  let v := A.col i
  let B := A - a⁻¹ • vecMulVec v (star v)
  let Q := (1 : Square d) - a⁻¹ • vecMulVec (Pi.single i 1) (star v)
  have hs : star a = a := ha.isHermitian.apply i i
  have hb : Bᴴ = B := by
    unfold B
    rw [conjTranspose_sub,ha.isHermitian.eq,conjTranspose_smul,conjTranspose_vecMulVec,
      star_star,star_inv₀,hs]
  have hc : B.col i = 0 := by
    ext j
    change v j - a⁻¹ * (v j * star a) = 0
    rw [hs,mul_comm (v j),← mul_assoc,inv_mul_cancel₀ hi.ne',one_mul,sub_self]
  have hq (X : Square d) : X*Q = X - a⁻¹ • vecMulVec (X.col i) (star v) := by
    unfold Q
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
      mul_vecMulVec,mulVec_single_one]
  have h₁ : A*Q = B := hq A
  have h₂ : B*Q = B := by rw [hq,hc,zero_vecMulVec,smul_zero,sub_zero]
  have h₃ : Qᴴ*A = B := by
    have h := congrArg Matrix.conjTranspose h₁
    rwa [conjTranspose_mul,ha.isHermitian.eq,hb] at h
  refine ⟨?_,hc,?_⟩
  · have h := ha.conjTranspose_mul_mul_same Q
    rwa [h₃,h₂] at h
  · change B.mulVecLin.range ≤ _
    rw [← h₁,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

theorem pivot_drop (hb : B.PosSemidef) {i : Fin d} (hi : 0 < A i i)
    (hc : B.col i = 0) (hr : B.mulVecLin.range ≤ A.mulVecLin.range) :
    B.rank < A.rank := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨hr,?_⟩
  intro h
  have hv : A.col i ∈ A.mulVecLin.range := ⟨Pi.single i 1,by rw [mulVecLin_apply,mulVec_single_one]⟩
  obtain ⟨x,hx⟩ := h hv
  have hz (j : Fin d) : B i j = 0 := by
    rw [← hb.isHermitian.apply,show B j i = 0 from congrFun hc j,star_zero]
  exact hi.ne' (by simpa [mulVecLin_apply,mulVec,dotProduct,hz] using (congrFun hx i).symm)

theorem pivot (ha : A.PosSemidef) (hn : A ≠ 0) (hf : ∀ i j, F.admits (A i j)) :
    ∃ (a : ℂ) (v : Fin d → ℂ) (B : Square d), 0 ≤ a ∧ F.admits a ∧
      (∀ i, F.admits (v i)) ∧ B.PosSemidef ∧ (∀ i j, F.admits (B i j)) ∧
      B.rank + 1 = A.rank ∧ A = B + a • vecMulVec v (star v) := by
  obtain ⟨i,hi⟩ := pivot_index ha hn
  let a := (A i i)⁻¹
  let v := A.col i
  let T := a • vecMulVec v (star v)
  let B := A - T
  obtain ⟨hb,hc,hr⟩ := pivot_split ha hi
  have hlt : B.rank < A.rank := pivot_drop hb hi hc hr
  have he : A = B + T := (sub_add_cancel A T).symm
  have hfa : F.admits a := Coeff.inv (hf i i)
  have hfv (j) : F.admits (v j) := hf j i
  refine ⟨a,v,B,inv_nonneg.mpr hi.le,hfa,hfv,hb,?_,?_,he⟩
  · exact fun j l => Coeff.sub (hf j l) (Coeff.mul hfa (Coeff.mul (hfv j) (Coeff.conj (hfv l))))
  · have hT : T.rank ≤ 1 := by
      unfold T
      rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
        (show a ≠ 0 from inv_ne_zero hi.ne'))]
      exact rank_vecMulVec_le _ _
    have hm := RankCost.add B T
    rw [← he] at hm
    omega

end BoundaryDomains.Factor
