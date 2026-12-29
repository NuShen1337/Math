import Theoretical.Foundations.HermitianForms.SpectralWeights
import Statement.Foundations.Groups.GroupData
import Mathlib.Analysis.Matrix.PosDef

/-! # Overlaps of the eigenbases of three normalized forms -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped ComplexConjugate
open RankCost

variable {d : ℕ}

theorem swap_weight (U V : Frame d) (i j : Fin d) : weight U V i j = weight V U j i := by
  have he : ((V : Sq d)ᴴ * (U : Sq d)) j i =
      conj (((U : Sq d)ᴴ * (V : Sq d)) i j) := by
    change _ = (((U : Sq d)ᴴ * (V : Sq d))ᴴ) j i
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  unfold weight
  rw [he,Complex.normSq_conj]

theorem frame_cancel (U : Frame d) : (U : Sq d)ᴴ * (U : Sq d) = 1 :=
  Unitary.coe_star_mul_self U

theorem frame_back (U : Frame d) : (U : Sq d) * (U : Sq d)ᴴ = 1 :=
  Unitary.coe_mul_star_self U

theorem overlap_mean (U V : Frame d) (a : Fin d → ℝ) (i : Fin d) :
    ∑ j, weight U V i j * a j =
     (((U : Sq d)ᴴ * resolve V a * (U : Sq d)) i i).re := by
  let M := (U : Sq d)ᴴ * (V : Sq d)
  have h : (U : Sq d)ᴴ * resolve V a * (U : Sq d) =
      M * diagonal (fun k => (a k : ℂ)) * Mᴴ := by
    simp only [resolve,M,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [h,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem overlap_sum (U V : Frame d) (i : Fin d) : ∑ j, weight U V i j = 1 := by
  have h := overlap_mean U V (fun _ => 1) i
  simpa only [mul_one,resolve,Complex.ofReal_one,diagonal_one,Matrix.mul_one,
    frame_back,frame_cancel,Matrix.one_apply_eq,Complex.one_re] using h

theorem overlap_trace (U V : Frame d) (a b : Fin d → ℝ) :
    (resolve U a * resolve V b).trace.re =
    ∑ i, ∑ j, weight U V i j * (a i * b j) := by
  have h : (resolve U a * resolve V b).trace =
      (diagonal (fun k => (a k : ℂ)) * ((U : Sq d)ᴴ * resolve V b * (U : Sq d))).trace := by
    unfold resolve
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (U : Sq d)]
    simp only [Matrix.mul_assoc]
  rw [h,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,diagonal_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,← overlap_mean,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem normalized_total (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ)
    (h : ∑ i, resolve (U i) (a i) = 1) (i : Fin 3) (k : Fin d) :
    ∑ j, ∑ l, weight (U i) (U j) k l * a j l = 1 := by
  simp_rw [overlap_mean]
  rw [← Complex.re_sum,← Matrix.sum_apply,← Matrix.sum_mul,← Matrix.mul_sum,h,
    Matrix.mul_one,frame_cancel,Matrix.one_apply_eq,Complex.one_re]

theorem self_mean (U : Frame d) (a : Fin d → ℝ) (k : Fin d) :
    ∑ j, weight U U k j * a j = a k := by
  rw [overlap_mean,resolve,← Matrix.mul_assoc,← Matrix.mul_assoc,frame_cancel,Matrix.one_mul,
    Matrix.mul_assoc,frame_cancel,Matrix.mul_one,diagonal_apply_eq,Complex.ofReal_re]

theorem skip_center (i : Fin 3) (f : Fin 3 → ℝ) :
    (∑ j, if i = j then 0 else f j) = (∑ j, f j) - f i := by
  refine eq_sub_iff_add_eq.mpr ?_
  conv_lhs => rhs; rw [← Fintype.sum_ite_eq i f]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem pair_total (U : Fin 3 → Frame d) (i : Fin 3 × Fin d) :
    ∑ j, pairWeight U i j = 2 := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,sum_ite_irrel,sum_const_zero,overlap_sum]
  rw [skip_center]
  norm_num

theorem pair_mean (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ)
    (h : ∑ i, resolve (U i) (a i) = 1) (i : Fin 3 × Fin d) :
    ∑ j, pairWeight U i j * a j.1 j.2 = 1 - a i.1 i.2 := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero]
  rw [skip_center,normalized_total U a h,self_mean]

theorem pair_symmetric (U : Fin 3 → Frame d) (i j : Fin 3 × Fin d) :
    pairWeight U i j = pairWeight U j i := by
  unfold pairWeight
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h,ite_eq_left h.symm]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),swap_weight]

theorem pair_trace (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ) :
    (∑ i, ∑ j, pairWeight U i j * (a i.1 i.2 * a j.1 j.2)) =
    ∑ i, ∑ j, if i = j then 0 else
      (resolve (U i) (a i) * resolve (U j) (a j)).trace.re := by
  simp only [Fintype.sum_prod_type,pairWeight,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,
    overlap_trace]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [sum_ite_irrel,sum_const_zero]

theorem pair_center (U : Fin 3 → Frame d) :
    (∑ i, ∑ j, pairWeight U i j * (1/4)) = 3*(d:ℝ)/2 := by
  simp_rw [← Finset.sum_mul,pair_total]
  simp only [Fintype.card_prod,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem normalized_lower (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ)
    (h : ∑ i, resolve (U i) (a i) = 1)
    (ha : ∀ i k, 0 ≤ a i k) (ha' : ∀ i k, a i k < 1) :
    (∑ i, ∑ k, (a i k - 1/3)^2) / 512 ≤
    2 * (∑ i, ∑ j, if i = j then 0 else
      (resolve (U i) (fun k => a i k/(1-a i k)) *
       resolve (U j) (fun k => a j k/(1-a j k))).trace.re) - 3*d := by
  have hp (i j : Fin 3 × Fin d) : 0 ≤ pairWeight U i j := by
    unfold pairWeight
    split
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  have hw := weights_lower (fun i => a i.1 i.2) (pairWeight U)
    (fun i => ha i.1 i.2) (fun i => ha' i.1 i.2) hp (pair_symmetric U)
    (pair_total U) (pair_mean U a h)
  simp only [mul_sub,Finset.sum_sub_distrib] at hw
  rw [pair_trace U (fun i k => a i k/(1-a i k)),pair_center,Fintype.sum_prod_type] at hw
  linarith

end BoundaryDomains.Forms
