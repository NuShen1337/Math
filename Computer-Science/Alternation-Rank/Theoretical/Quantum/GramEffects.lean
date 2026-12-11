import Theoretical.Quantum.GramRealization
import Theoretical.Quantum.HelstromEffectModel

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace NPOracle

variable {I : Type} [Fintype I] [DecidableEq I]

private def joinOutcomes (v : Bool → EuclideanSpace ℂ I) : EuclideanSpace ℂ (Bool × I) :=
  WithLp.toLp 2 fun x => v x.1 x.2

omit [DecidableEq I] in
private theorem inner_join_outcomes (v w : Bool → EuclideanSpace ℂ I) :
    inner ℂ (joinOutcomes v) (joinOutcomes w) = inner ℂ (v false) (w false) + inner ℂ (v true) (w true) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

private theorem root_hermitian (M : Matrix I I ℂ) : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian

private theorem root_product (M : Matrix I I ℂ) (h : M.PosSemidef) : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
  have hn : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr h
  rw [root_hermitian, ← pow_two, CFC.sq_sqrt M]

private noncomputable def firstStandard (j : I) : EuclideanSpace ℂ (Bool × I) :=
  joinOutcomes fun b => if b then 0 else EuclideanSpace.single j 1

private theorem first_standard_inner (i j : I) :
    inner ℂ (firstStandard i) (firstStandard j) = (1 : Matrix I I ℂ) i j := by
  rw [firstStandard, firstStandard, inner_join_outcomes]
  simp only [Bool.false_eq_true, ite_false, ite_true, inner_zero_left, add_zero]
  rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply]
  have ho := (EuclideanSpace.basisFun I ℂ).orthonormal
  by_cases h : i = j
  · subst j
    simp [inner_self_eq_norm_sq_to_K]
  · rw [ho.inner_eq_zero h, Matrix.one_apply_ne h]

private theorem root_column_sum (G : Matrix I I ℂ) (j : I) :
    joinOutcomes (fun b => if b then 0 else gramColumns G j) =
      ∑ k, (CFC.sqrt G k j) • firstStandard k := by
  apply PiLp.ext
  rintro ⟨b, k⟩
  cases b <;> simp [WithLp.ofLp_sum, Finset.sum_apply, firstStandard, joinOutcomes, gramColumns,
    EuclideanSpace.single, PiLp.single_apply]

private def outcomeCoordinates (v : I → EuclideanSpace ℂ (Bool × I)) (b : Bool) : Matrix I I ℂ :=
  Matrix.of fun k j => v j (b, k)

omit [DecidableEq I] in
private theorem coordinate_gram_sum (v : I → EuclideanSpace ℂ (Bool × I)) :
    (outcomeCoordinates v false)ᴴ * outcomeCoordinates v false +
      (outcomeCoordinates v true)ᴴ * outcomeCoordinates v true = Matrix.gram ℂ v := by
  ext i j
  simp only [Matrix.add_apply, Matrix.gram_apply, ← inner_matrix_col_col]
  have h (j : I) : joinOutcomes (fun b => WithLp.toLp 2 ((outcomeCoordinates v b)ᵀ j)) = v j := rfl
  have hi := inner_join_outcomes (fun b => WithLp.toLp 2 ((outcomeCoordinates v b)ᵀ i))
    (fun b => WithLp.toLp 2 ((outcomeCoordinates v b)ᵀ j))
  rw [h, h] at hi
  exact hi.symm

/-- Every PSD decomposition of a Gram matrix is induced by a binary effect
on its canonical square-root realization. -/
theorem binary_effect_of_gram_split {G P Q : Matrix I I ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hSum : P + Q = G) :
    ∃ E : Matrix I I ℂ, IsBinaryEffect E ∧ P = CFC.sqrt G * E * CFC.sqrt G := by
  classical
  let x (i : I) := joinOutcomes (fun b => if b then 0 else gramColumns G i)
  let y (i : I) := joinOutcomes (fun b => if b then gramColumns Q i else gramColumns P i)
  have hG : G.PosSemidef := hSum ▸ hP.add hQ
  have hx : Matrix.gram ℂ x = G := by
    calc
      _ = Matrix.gram ℂ (gramColumns G) := by
        ext i j
        simp [x, Matrix.gram_apply, inner_join_outcomes]
      _ = _ := gram_columns G hG
  have hy : Matrix.gram ℂ y = G := by
    calc
      _ = Matrix.gram ℂ (gramColumns P) + Matrix.gram ℂ (gramColumns Q) := by
        ext i j
        simp [y, Matrix.gram_apply, inner_join_outcomes]
      _ = _ := by rw [gram_columns _ hP, gram_columns _ hQ, hSum]
  obtain ⟨U, hU⟩ := exists_isometry_of_equal_gram x y (hx.trans hy.symm)
  let v (i : I) := U (firstStandard i)
  let R₀ := outcomeCoordinates v false
  let R₁ := outcomeCoordinates v true
  have hR : R₀ᴴ * R₀ + R₁ᴴ * R₁ = 1 := by
    rw [coordinate_gram_sum]
    ext i j
    exact (U.inner_map_map _ _).trans (first_standard_inner i j)
  have hblock (b : Bool) :
      outcomeCoordinates v b * CFC.sqrt G = if b then CFC.sqrt Q else CFC.sqrt P := by
    have he (j : I) : ∑ k, CFC.sqrt G k j • v k = y j := by
      have hu := hU j
      rw [show x j = ∑ k, CFC.sqrt G k j • firstStandard k from root_column_sum G j,
        map_sum] at hu
      simpa only [map_smul, v] using hu
    ext i j
    have h := congrArg (fun u : EuclideanSpace ℂ (Bool × I) => u (b, i)) (he j)
    cases b <;> simpa [Matrix.mul_apply, outcomeCoordinates, WithLp.ofLp_sum, Finset.sum_apply, y,
      joinOutcomes, gramColumns, mul_comm] using h
  let E := R₀ᴴ * R₀
  have hE : IsBinaryEffect E := by
    refine ⟨Matrix.posSemidef_conjTranspose_mul_self R₀, ?_⟩
    have he : 1 - E = R₁ᴴ * R₁ := by rw [← hR, add_sub_cancel_left]
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self R₁
  have hzero : R₀ * CFC.sqrt G = CFC.sqrt P := hblock false
  refine ⟨E, hE, ?_⟩
  calc
    P = (CFC.sqrt P)ᴴ * CFC.sqrt P := (root_product P hP).symm
    _ = (R₀ * CFC.sqrt G)ᴴ * (R₀ * CFC.sqrt G) := by rw [hzero]
    _ = _ := by simp only [Matrix.conjTranspose_mul, root_hermitian, E, Matrix.mul_assoc]

/-- The positive and complementary parts induced by a binary effect add up to
the original positive Gram matrix. -/
theorem gram_split_of_binary_effect {G E : Matrix I I ℂ} (hG : G.PosSemidef) (hE : IsBinaryEffect E) :
    (CFC.sqrt G * E * CFC.sqrt G).PosSemidef ∧
    (CFC.sqrt G * (1 - E) * CFC.sqrt G).PosSemidef ∧
    CFC.sqrt G * E * CFC.sqrt G + CFC.sqrt G * (1 - E) * CFC.sqrt G = G := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [root_hermitian] using hE.1.conjTranspose_mul_mul_same (CFC.sqrt G)
  · simpa only [root_hermitian] using hE.2.conjTranspose_mul_mul_same (CFC.sqrt G)
  · rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    simpa only [root_hermitian] using root_product G hG

end NPOracle
