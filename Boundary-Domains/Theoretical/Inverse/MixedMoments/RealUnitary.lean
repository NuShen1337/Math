import Theoretical.Inverse.MixedMoments.SpectralRotation

/-! # A self-adjoint contraction as a unitary real part -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ} {A : Square d}

theorem real_unitary (hA : A.IsHermitian) (ha : ‖A‖ ≤ 1) :
    ∃ V : Frame d, V.val + star V.val = (2:ℂ) • A := by
  let U := hA.eigenvectorUnitary
  let a := hA.eigenvalues
  let B := resolve U (fun i => Real.sqrt (1-a i*a i))
  have he : A = resolve U a := hA.spectral_theorem
  have hs : ∀ i, |a i| ≤ 1 := (diagonal_norm U a _ zero_le_one).mp (by rwa [← he])
  have hb : Bᴴ = B := resolve_star _ _
  have h : A*A+B*B = 1 := by
    unfold B
    rw [he,resolve_mul,resolve_mul,resolve_add,← resolve_one U]
    congr 1
    funext i
    have hp : 0 ≤ 1-a i*a i := by nlinarith [(abs_le.mp (hs i)).1,(abs_le.mp (hs i)).2]
    rw [Real.mul_self_sqrt hp]
    ring
  have hc : A*B = B*A := by
    unfold B
    rw [he,resolve_mul,resolve_mul]
    exact congrArg (resolve U) (funext fun _ => mul_comm _ _)
  let X := A + Complex.I • B
  let Y := A - Complex.I • B
  have hx : star X = Y := by
    simp [X,Y,star_eq_conjTranspose,hA.eq,hb,sub_eq_add_neg]
  have hxy : X*Y = 1 := by
    unfold X Y
    rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.mul_smul,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,hc]
    exact Eq.trans (by abel) h
  have hu : X ∈ unitary (Square d) :=
    ⟨by rw [hx,mul_eq_one_comm.mp hxy],by rw [hx,hxy]⟩
  refine ⟨⟨X,hu⟩,?_⟩
  change X + star X = (2:ℂ) • A
  rw [hx,two_smul]
  unfold X Y
  abel

end BoundaryDomains.Moment
