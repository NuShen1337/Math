import Statement.Foundations.Groups.GroupData
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-! # Rank costs of a product, a change of coefficients, and a straight-line expansion -/

noncomputable section
namespace BoundaryDomains.RankCost

open Matrix Module

variable {d : ℕ}

theorem add (A B : Sq d) : (A+B).rank ≤ A.rank+B.rank := by
  rw [rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem neg (A : Sq d) : (-A).rank = A.rank := by
  rw [← neg_one_smul ℂ A,rank_smul_of_mem_nonZeroDivisors A
      (mem_nonZeroDivisors_of_ne_zero (show (-1:ℂ) ≠ 0 by norm_num))]

theorem sub (A B : Sq d) : (A-B).rank ≤ A.rank+B.rank := by
  rw [sub_eq_add_neg]
  exact (add A (-B)).trans (by rw [neg])

theorem triangle (A B C : Sq d) : (A-C).rank ≤ (A-B).rank + (B-C).rank := by
  simpa only [sub_add_sub_cancel] using add (A-B) (B-C)

theorem sylvester (A B : Sq d) : A.rank + B.rank ≤ d + (A*B).rank := by
  let f := A.mulVecLin
  let K := B.mulVecLin.range
  have h := (f.domRestrict K).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (K.equivSubtypeMap _).finrank_eq] at h
  have he := f.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at he
  have hk := Submodule.finrank_mono
    (Submodule.map_comap_le K.subtype (LinearMap.ker f))
  rw [rank,rank,rank,mulVecLin_mul,LinearMap.range_comp]
  change finrank ℂ f.range + finrank ℂ K ≤ d + finrank ℂ (K.map f)
  omega

theorem coeff_rank (σ : ℂ ≃+* ℂ) (A : Sq d) :
    (σ.toRingHom.mapMatrix A).rank = A.rank := by
  let φ := (σ.toRingHom.mapMatrix : Sq d →+* Sq d)
  obtain ⟨V,U,e,hV,hU,h⟩ := A.exists_rank_normal_form
  have hfix : φ (V * A * U) = V * A * U := by
    rw [h]
    ext i j
    change σ ((fromBlocks (1 : Sq A.rank) 0 0 0) (e i) (e j)) = _
    simp only [submatrix_apply]
    cases e i <;> cases e j <;> simp [Matrix.one_apply,apply_ite σ]
  rw [map_mul,map_mul] at hfix
  have hh := congrArg Matrix.rank hfix
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (hU.map φ)),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (hV.map φ)),
    rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hU),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hV)] at hh
  exact hh

theorem power_shortening (Z X Y T : Sq d) :
    (quartic Z).rank ≤ (T-Y-X-Z+1).rank + (T-Y*Z).rank + (Y-X*Z).rank + (X-Z*Z).rank := by
  have he : quartic Z = T-Y-X-Z+1 - (T-Y*Z) - (Y-X*Z)*(Z-1) - (X-Z*Z)*(Z^2-Z-1) := by
    unfold quartic
    noncomm_ring
  rw [he]
  refine (sub _ _).trans (Nat.add_le_add ?_ (rank_mul_le_left _ _))
  exact (sub _ _).trans (Nat.add_le_add (sub _ _) (rank_mul_le_left _ _))

theorem power_sharp (Z : Sq d) :
    (Z^4-Z^3-Z^2-Z+1).rank + (Z^4-Z^3*Z).rank + (Z^3-Z^2*Z).rank +
      (Z^2-Z*Z).rank = (quartic Z).rank := by
  have h4 : Z^4=Z^3*Z := pow_succ _ _
  have h3 : Z^3=Z^2*Z := pow_succ _ _
  simp only [quartic,h4,h3,sq,sub_self,rank_zero,add_zero]

theorem prefix_step (X Y T L : Sq d) :
    (T-L*X).rank ≤ (T-L*Y).rank + (Y-X).rank := by
  refine (triangle T (L*Y) (L*X)).trans (Nat.add_le_add_left ?_ _)
  rw [← mul_sub]
  exact rank_mul_le_right _ _

end BoundaryDomains.RankCost
