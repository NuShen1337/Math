import Theoretical.Scoring
import Statement.Lists

/-! Identifying the recovered isometries with the complex unitary matrices in the two rank problems. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

open Matrix BoundaryDomains
open scoped Matrix

variable {d : ℕ}

def endo (U : Iso D) : Op D := U.toLinearEquiv.toLinearMap

omit [FiniteDimensional ℂ D] in
@[simp] theorem cancel₁ (U : Iso D) : endo U * endo U.symm = 1 := by
  ext x
  exact U.apply_symm_apply x

omit [FiniteDimensional ℂ D] in
@[simp] theorem cancel₂ (U : Iso D) : endo U.symm * endo U = 1 := by
  ext x
  exact U.symm_apply_apply x

def mat (U : Iso (Space d)) : Square d := toEuclideanLin.symm (endo U)

theorem mat_mem (U : Iso (Space d)) : mat U ∈ unitary (Square d) := by
  rw [mat,toEuclideanLin_eq_toLin_orthonormal]
  exact U.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin d) ℂ)
    (EuclideanSpace.basisFun (Fin d) ℂ)

theorem lin_one : toEuclideanLin (1 : Square d) = 1 := toLpLin_one 2

theorem lin_mul (A B : Square d) :
    toEuclideanLin (A * B) = toEuclideanLin A * toEuclideanLin B := toLpLin_mul_same 2 A B

theorem lin_mat (U : Iso (Space d)) : toEuclideanLin (mat U) = endo U :=
  toEuclideanLin.apply_symm_apply _

theorem lin_star (U : Iso (Space d)) : toEuclideanLin (mat U)ᴴ = endo U.symm := by
  have h : (mat U)ᴴ * mat U = 1 := (mat_mem U).1
  have he := congrArg toEuclideanLin h
  rw [lin_mul,lin_mat,lin_one] at he
  calc
    _ = toEuclideanLin (mat U)ᴴ * (endo U * endo U.symm) := by rw [cancel₁,mul_one]
    _ = _ := by rw [← mul_assoc,he,one_mul]

theorem iso_of_mat (A : Square d) (h : A ∈ unitary (Square d)) :
    ∃ U : Iso (Space d), mat U = A := by
  have hh : Aᴴ * A = 1 := h.1
  have he := congrArg toEuclideanLin hh
  rw [lin_mul,toEuclideanLin_conjTranspose_eq_adjoint,lin_one] at he
  have hi (x y : Space d) :
      ⟪toEuclideanLin A x,toEuclideanLin A y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [← adjoint_inner_right,← Module.End.mul_apply,he,Module.End.one_apply]
  let f := (toEuclideanLin A).isometryOfInner hi
  have hf : Function.Surjective f := LinearMap.surjective_of_injective
    (f := f.toLinearMap) f.injective
  refine ⟨LinearIsometryEquiv.ofSurjective f hf, ?_⟩
  exact toEuclideanLin.symm_apply_apply A

theorem rank_lin (A : Square d) : rk (toEuclideanLin A) = A.rank :=
  PackingToRank.dim_imageSpace A

namespace Formula
variable {X : Type} (f : Formula X) (U : X → Iso D)

omit [FiniteDimensional ℂ D] in
theorem initial (k) (h : f.prev k = none) : f.walk U k = endo (f.move U k) := by
  rw [f.recurrence,h]
  exact mul_one _

omit [FiniteDimensional ℂ D] in
theorem next_value (k l) (h : f.prev k = some l) :
    f.walk U k = endo (f.move U k) * f.walk U l := by
  rw [f.recurrence,h]
  rfl

end Formula

def Formula.term {X : Type} (f : Formula X) (U : X → Iso D) (k : Fin f.n) : Op D :=
  pm (f.neg k) • f.walk U k

omit [FiniteDimensional ℂ D] in
theorem site_eval (U : Seven → Iso D) (i : Fin 5) :
    (siteList i).residual U = 1 - endo (U (ui i)) := by
  change (∑ k ∈ ({0,1} : Finset (Fin 2)), (siteList i).term U k) = _
  erw [Finset.sum_insert (by decide),Finset.sum_singleton]
  unfold Formula.term
  erw [(siteList i).initial U _ rfl,(siteList i).initial U _ rfl]
  change (1 : ℂ) • (1 : Op D) + (-1 : ℂ) • endo (U (ui i)) = _
  rw [one_smul,neg_smul,one_smul,sub_eq_add_neg]

omit [FiniteDimensional ℂ D] in
theorem square_eval (U : Seven → Iso D) :
    squareList.residual U = (endo (U v) + endo (U v).symm)^2 - endo (U w) - endo (U w).symm := by
  change (∑ k ∈ ({1,3,4,5,6,7} : Finset (Fin 8)), squareList.term U k) = _
  repeat erw [Finset.sum_insert (by decide)]
  erw [Finset.sum_singleton]
  unfold Formula.term
  erw [squareList.next_value U (1 : Fin 8) (0 : Fin 8) rfl,
    squareList.next_value U (3 : Fin 8) (2 : Fin 8) rfl]
  erw [squareList.initial U (0 : Fin 8) rfl,
    squareList.initial U (2 : Fin 8) rfl,
    squareList.initial U (4 : Fin 8) rfl,
    squareList.initial U (5 : Fin 8) rfl,
    squareList.initial U (6 : Fin 8) rfl,
    squareList.initial U (7 : Fin 8) rfl]
  let V := endo (U v)
  let V' := endo (U v).symm
  let W := endo (U w)
  let W' := endo (U w).symm
  change (1 : ℂ) • (V * V) + ((1 : ℂ) • (V' * V') + ((1 : ℂ) • (1 : Op D) +
    ((1 : ℂ) • (1 : Op D) + ((-1 : ℂ) • W + (-1 : ℂ) • W')))) =
    (V+V')^2 - W - W'
  have h₁ : V * V' = 1 := cancel₁ _
  have h₂ : V' * V = 1 := cancel₂ _
  simp only [one_smul, neg_smul, pow_two,add_mul,mul_add,h₁,h₂]
  abel

omit [FiniteDimensional ℂ D] in
theorem sum_eval (U : Seven → Iso D) :
    sumList.residual U = endo (U v) + endo (U v).symm -
      ∑ i : Fin 5, (endo (U (ui i)) + endo (U (ui i)).symm) := by
  change (∑ k : Fin 12, sumList.term U k) = _
  erw [show (Finset.univ : Finset (Fin 12)) = {0,1,2,3,4,5,6,7,8,9,10,11} by decide]
  repeat erw [Finset.sum_insert (by decide)]
  erw [Finset.sum_singleton]
  unfold Formula.term
  repeat erw [sumList.initial U _ rfl]
  change (1 : ℂ) • endo (U v) +
    ((1 : ℂ) • endo (U v).symm +
    ((-1 : ℂ) • endo (U (ui 0)) +
    ((-1 : ℂ) • endo (U (ui 0)).symm +
    ((-1 : ℂ) • endo (U (ui 1)) +
    ((-1 : ℂ) • endo (U (ui 1)).symm +
    ((-1 : ℂ) • endo (U (ui 2)) +
    ((-1 : ℂ) • endo (U (ui 2)).symm +
    ((-1 : ℂ) • endo (U (ui 3)) +
    ((-1 : ℂ) • endo (U (ui 3)).symm +
    ((-1 : ℂ) • endo (U (ui 4)) +
    ((-1 : ℂ) • endo (U (ui 4)).symm))))))))))) = _
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, one_smul, neg_smul]
  norm_num
  abel

omit [FiniteDimensional ℂ D] in
theorem scalar_eval (U : Fin 3 → Iso D) :
    scalarList.residual U = (2 : ℂ) • (endo (U 0) + endo (U 0).symm) - 1 := by
  change (∑ k : Fin 5, scalarList.term U k) = _
  erw [show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  repeat erw [Finset.sum_insert (by decide)]
  erw [Finset.sum_singleton]
  unfold Formula.term
  repeat erw [scalarList.initial U _ rfl]
  change (1 : ℂ) • endo (U 0) + ((1 : ℂ) • endo (U 0).symm +
    ((1 : ℂ) • endo (U 0) + ((1 : ℂ) • endo (U 0).symm + (-1 : ℂ) • (1 : Op D)))) = _
  simp only [one_smul,neg_smul,two_smul]
  abel

omit [FiniteDimensional ℂ D] in
theorem commute_eval (U : Fin 3 → Iso D) (i : Fin 3) :
    (commuteList i).residual U = endo (U i) * endo (U 0) - endo (U 0) * endo (U i) := by
  change (∑ k ∈ ({1,3} : Finset (Fin 4)), (commuteList i).term U k) = _
  erw [Finset.sum_insert (by decide),Finset.sum_singleton]
  unfold Formula.term
  erw [(commuteList i).next_value U (1 : Fin 4) (0 : Fin 4) rfl,
    (commuteList i).next_value U (3 : Fin 4) (2 : Fin 4) rfl,
    (commuteList i).initial U (0 : Fin 4) rfl, (commuteList i).initial U (2 : Fin 4) rfl]
  change (1 : ℂ) • (endo (U i) * endo (U 0)) + (-1 : ℂ) • (endo (U 0) * endo (U i)) = _
  rw [one_smul,neg_smul,one_smul,sub_eq_add_neg]

omit [FiniteDimensional ℂ D] in
theorem defect_eval (U : Fin 3 → Iso D) :
    defectList.residual U =
      endo (U 1) * endo (U 2) - endo (U 0) * endo (U 2) * endo (U 1) := by
  change (∑ k ∈ ({1,4} : Finset (Fin 5)), defectList.term U k) = _
  erw [Finset.sum_insert (by decide),Finset.sum_singleton]
  unfold Formula.term
  erw [defectList.next_value U (1 : Fin 5) (0 : Fin 5) rfl,
    defectList.next_value U (4 : Fin 5) (3 : Fin 5) rfl,
    defectList.next_value U (3 : Fin 5) (2 : Fin 5) rfl,
    defectList.initial U (0 : Fin 5) rfl, defectList.initial U (2 : Fin 5) rfl]
  change (1 : ℂ) • (endo (U 1) * endo (U 2)) +
    (-1 : ℂ) • (endo (U 0) * (endo (U 2) * endo (U 1))) = _
  rw [one_smul,neg_smul,one_smul,sub_eq_add_neg,mul_assoc]

end Fifteen
end
