import Statement.Foundations.Groups.RotationData
import Theoretical.Foundations.RankObstruction.Quartic
import Theoretical.Foundations.Tables.Transport

/-! # The exact half-cost assignment for the unweighted relation -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix RankCost

variable {d : ℕ}

theorem paired_mul (A B C D E F G H : Sq d) :
    paired A B C D * paired E F G H =
      paired (A*E+B*G) (A*F+B*H) (C*E+D*G) (C*F+D*H) := by
  simp only [paired,reindex_apply,submatrix_mul_equiv,fromBlocks_multiply]

theorem paired_star (A B C D : Sq d) :
    star (paired A B C D) = paired (star A) (star C) (star B) (star D) := by
  simp only [paired,star_eq_conjTranspose,conjTranspose_reindex,fromBlocks_conjTranspose]

theorem paired_trace (A B C D : Sq d) :
    (paired A B C D).trace = A.trace + D.trace := by
  rw [paired,reindex_trace]
  simp [Matrix.trace,Fintype.sum_sum_type]

theorem paired_one (d : ℕ) : paired (1 : Sq d) 0 0 1 = 1 := by
  rw [paired,fromBlocks_one]
  simp

theorem rotation_star (d : ℕ) (x y : ℝ) :
    star (rotation d x y) = rotation d x (-y) := by
  simp only [rotation,paired_star,flat,star_smul,star_one,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_neg,map_neg,neg_neg]

theorem rotation_inverse (d : ℕ) {x y : ℝ} (h : x^2+y^2=1) :
    rotation d x y * rotation d x (-y) = 1 := by
  have h' : (x : ℂ)*x + (y : ℂ)*y = 1 := by exact_mod_cast (by nlinarith : x*x+y*y=1)
  rw [rotation,rotation,paired_mul,← paired_one d]
  simp only [flat,neg_neg,Complex.ofReal_neg,smul_mul_assoc,mul_smul_comm,
    Matrix.one_mul,smul_smul,← add_smul]
  congr 1
  · rw [h',one_smul]
  · rw [show -(y : ℂ)*x + (x : ℂ)*y = 0 by ring,zero_smul]
  · rw [show (x : ℂ)* -y + (y : ℂ)*x = 0 by ring,zero_smul]
  · rw [neg_mul_neg,add_comm,h',one_smul]

theorem rotation_unitary (d : ℕ) {x y : ℝ} (h : x^2+y^2=1) :
    rotation d x y ∈ unitary (Sq (d+d)) := by
  constructor
  · rw [rotation_star]
    simpa only [neg_neg] using rotation_inverse d (x:=x) (y:=-y) (by simpa)
  · rw [rotation_star,rotation_inverse d h]

theorem rotation_sum (d : ℕ) (x y : ℝ) :
    rotation d x y + star (rotation d x y) = ((2:ℂ)*x) • (1 : Sq (d+d)) := by
  rw [rotation_star,rotation,rotation,paired,paired,Complex.ofReal_neg]
  change reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (flat d x) (flat d y) (flat d (-y)) (flat d x) +
      fromBlocks (flat d x) (flat d (-y)) (flat d (- -y)) (flat d x)) = _
  rw [fromBlocks_add]
  simp only [flat,neg_neg,← add_smul,add_neg_cancel,neg_add_cancel,zero_smul]
  rw [two_mul (x : ℂ),← paired_one d]
  change _ = reindex finSumFinEquiv finSumFinEquiv
    (((x : ℂ)+x) • fromBlocks (1 : Sq d) 0 0 (1 : Sq d))
  rw [fromBlocks_smul,smul_zero]

theorem rotation_quartic (d : ℕ) {x y : ℝ} (h : x^2+y^2=1) (hx : 2*(x:ℂ)=smallTrace) :
    quartic (rotation d x y) = 0 := by
  let Z := rotation d x y
  have hu := (rotation_unitary d h).1
  have hs : Z + star Z = smallTrace • (1 : Sq (d+d)) := by
    simpa only [hx] using rotation_sum d x y
  have hq : quadratic smallTrace Z = 0 := by
    have ht := congrArg (fun A => A * Z) hs
    change (Z+star Z)*Z = _ at ht
    rw [add_mul,show star Z * Z = 1 from hu,smul_mul_assoc,Matrix.one_mul] at ht
    rw [quadratic,sq,← ht,sub_add_eq_sub_sub,sub_self,zero_sub,neg_add_cancel]
  rw [factor_quartic,hq,Matrix.zero_mul]

theorem signPair_sq (d : ℕ) : signPair d * signPair d = 1 := by
  rw [signPair,paired_mul]
  simp [paired_one]

theorem signPair_star (d : ℕ) : star (signPair d) = signPair d := by
  simp [signPair,paired_star]

theorem reflected_rotation (d : ℕ) (x y : ℝ) :
    star (signPair d * rotation d x y) = signPair d * rotation d x y := by
  rw [star_mul,signPair_star,rotation_star,rotation,rotation,signPair,paired_mul,paired_mul]
  simp [flat]

theorem reflected_trace (d : ℕ) (x y : ℝ) :
    (signPair d * rotation d x y).trace = 0 := by
  rw [signPair,rotation,paired_mul,paired_trace]
  simp

theorem difference_of_reflection {n : ℕ} {W Z : Sq n}
    (hw : W*W=1) (hw' : star W=W) (hz : Z ∈ unitary (Sq n))
    (h : star (W*Z)=W*Z) (ht : (W*Z).trace=0) : 2*(Z-W).rank ≤ n := by
  let A := W*Z
  let P : Sq n := (2:ℂ)⁻¹ • (1-A)
  have ha : star A = A := h
  have ha2 : A * A = 1 := by
    nth_rw 1 [← ha]
    unfold A
    rw [star_mul,hw',Matrix.mul_assoc,← Matrix.mul_assoc W W,hw,Matrix.one_mul]
    exact hz.1
  have hp : IsProjection P := by
    constructor
    · rw [← star_eq_conjTranspose]
      simp [P,ha]
    · have hh : ((1:Sq n)-A)*(1-A) = (2:ℂ) • ((1:Sq n)-A) := by
        rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,ha2,sub_sub_eq_add_sub,
          show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul]
        abel
      rw [show P = (2:ℂ)⁻¹ • (1-A) from rfl,smul_mul_assoc,mul_smul_comm,hh,smul_smul,
        smul_smul]
      norm_num
  have tr := hp.trace_eq_rank
  have hr : 2*P.rank=n := by
    have ht' : A.trace = 0 := ht
    rw [show P = (2:ℂ)⁻¹ • (1-A) from rfl,trace_smul,trace_sub,trace_one,Fintype.card_fin,
      ht',sub_zero,smul_eq_mul] at tr
    have h2 : (2:ℂ)*(P.rank:ℂ)=(n:ℂ) := by rw [← tr]; ring
    exact_mod_cast h2
  have he : Z-W = ((-2:ℂ) • W) * P := by
    rw [show P = (2:ℂ)⁻¹ • (1-A) from rfl,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_sub,Matrix.mul_one,show W*A = Z by rw [show A=W*Z from rfl,← Matrix.mul_assoc,hw,
      Matrix.one_mul]]
    norm_num
  rw [he]
  exact (Nat.mul_le_mul_left 2 (rank_mul_le_right _ P)).trans hr.le

theorem optimal_rotation (d : ℕ) :
    ∃ Z : Sq (d+d), Z ∈ unitary (Sq (d+d)) ∧ quartic Z = 0 ∧ (Z-signPair d).rank ≤ d := by
  let x := (1-Real.sqrt 13)/4
  let y := Real.sqrt (1-x^2)
  have hx : 2*(x : ℂ) = smallTrace := by
    simp only [x,smallTrace,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hp : 0 ≤ 1-x^2 := by
    unfold x
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num),Real.sqrt_nonneg 13]
  have hxy : x^2+y^2=1 := by rw [show y=Real.sqrt (1-x^2) from rfl,Real.sq_sqrt hp]; ring
  have hu := rotation_unitary d hxy
  have hr := difference_of_reflection (signPair_sq d) (signPair_star d) hu
    (reflected_rotation d x y) (reflected_trace d x y)
  exact ⟨rotation d x y,hu,rotation_quartic d hxy hx,by omega⟩

end BoundaryDomains.RootTable
