import Theoretical.Inverse.Estimates.GaugePolar
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # A complex contraction as the mean of two unitaries of its own order -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {T : Square d}

theorem circle_pair (U : Frame d) (s : Fin d → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    ∃ X Y : Frame d, X.val + Y.val = (2:ℂ) • resolve U (fun i => Real.sqrt (s i)) := by
  let A := resolve U (fun i => Real.sqrt (s i))
  let B := resolve U (fun i => Real.sqrt (1-s i))
  have ha : Aᴴ = A := resolve_star _ _
  have hb : Bᴴ = B := resolve_star _ _
  have h : A*A+B*B = 1 := by
    unfold A B
    rw [resolve_mul,resolve_mul,resolve_add,← resolve_one U]
    congr 1
    funext i
    rw [Real.mul_self_sqrt (hs i).1,Real.mul_self_sqrt (sub_nonneg.mpr (hs i).2)]
    ring
  have hc : A*B = B*A := by
    unfold A B
    rw [resolve_mul,resolve_mul]
    exact congrArg (resolve U) (funext fun _ => mul_comm _ _)
  let X := A + Complex.I • B
  let Y := A - Complex.I • B
  have hx : Xᴴ = Y := by
    simp [X,Y,ha,hb,conjTranspose_smul,sub_eq_add_neg]
  have hy : Yᴴ = X := by rw [← hx,conjTranspose_conjTranspose]
  have hxy : X*Y = 1 := by
    unfold X Y
    rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.mul_smul,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,hc]
    exact Eq.trans (by abel) h
  have hyx : Y*X = 1 := mul_eq_one_comm.mp hxy
  have hu : X ∈ unitary (Square d) := by
    exact ⟨by rw [star_eq_conjTranspose,hx,hyx],by rw [star_eq_conjTranspose,hx,hxy]⟩
  have hv : Y ∈ unitary (Square d) := by
    exact ⟨by rw [star_eq_conjTranspose,hy,hxy],by rw [star_eq_conjTranspose,hy,hyx]⟩
  refine ⟨⟨X,hu⟩,⟨Y,hv⟩,?_⟩
  change X + Y = (2:ℂ) • A
  unfold X Y
  rw [two_smul]
  abel

theorem two_phases (hT : ‖T‖ ≤ 1) :
    ∃ X Y : Frame d, X.val + Y.val = (2:ℂ) • T := by
  have h := posSemidef_conjTranspose_mul_self T
  let U := h.isHermitian.eigenvectorUnitary
  let a := h.isHermitian.eigenvalues
  let B := resolve U (fun i => Real.sqrt (a i))
  have he : Tᴴ*T = resolve U a := h.isHermitian.spectral_theorem
  have ha : ∀ i, 0 ≤ a i := h.eigenvalues_nonneg
  have hs : ∀ i, a i ∈ Set.Icc (0:ℝ) 1 := by
    let φ := Unitary.conjStarAlgAut ℂ (Square d) U
    have hu : ‖Tᴴ*T‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose_mul_self]
      exact (mul_le_of_le_one_left (norm_nonneg _) hT).trans hT
    rw [he] at hu
    change ‖φ (diagonal fun i => (a i:ℂ))‖ ≤ 1 at hu
    rw [StarAlgEquiv.norm_map,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one] at hu
    exact fun i => ⟨ha i,by simpa [Real.norm_eq_abs,abs_of_nonneg (ha i)] using hu i⟩
  have hb : Bᴴ*B = Tᴴ*T := by
    unfold B
    rw [resolve_star,resolve_mul,he]
    simp only [Real.mul_self_sqrt (ha _)]
  obtain ⟨V,-,hv⟩ := Alignment.align (F := .complex) (fun _ _ => trivial) (fun _ _ => trivial) hb
  obtain ⟨X,Y,hxy⟩ := circle_pair U a hs
  refine ⟨V*X,V*Y,?_⟩
  change V.val*X.val+V.val*Y.val = _
  rw [← Matrix.mul_add,hxy,Matrix.mul_smul,hv]

end BoundaryDomains.Program
