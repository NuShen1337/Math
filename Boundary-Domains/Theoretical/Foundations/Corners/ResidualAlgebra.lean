import Statement.Foundations.Experiments.ResidualData
import Theoretical.Foundations.Coefficients.FieldSupport
import Theoretical.Foundations.Tables.Edge
import Mathlib.Tactic.NoncommRing

/-! # Quadratic correction of a unitary vertex test -/

noncomputable section
namespace BoundaryDomains.Residual

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {U P : Square d}

theorem half_add (U : Square d) : half U + half U = 1-U := by
  unfold half
  rw [← add_smul, show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

theorem half_star (U : Square d) : (half U)ᴴ = half Uᴴ := by
  simp [half,conjTranspose_smul]

theorem half_sum (hu : U ∈ unitary (Square d)) :
    (half U)ᴴ + half U = (half U)ᴴ * half U + (half U)ᴴ * half U := by
  have h : Uᴴ*U=1 := hu.1
  have h' := congrArg Matrix.conjTranspose (half_add U)
  rw [conjTranspose_add,conjTranspose_sub,conjTranspose_one] at h'
  have he := congrArg (fun X : Square d => X * half U) h'
  simp only [Matrix.add_mul,Matrix.sub_mul,one_mul] at he
  rw [he]
  have hh : Uᴴ * half U = -(half U)ᴴ := by
    rw [half_star,half,half,Matrix.mul_smul,mul_sub,mul_one,h,← smul_neg,neg_sub]
  rw [hh]
  abel

theorem half_normal (hu : U ∈ unitary (Square d)) :
    half U * (half U)ᴴ = (half U)ᴴ * half U := by
  have hl : Uᴴ*U=1 := hu.1
  have hr : U*Uᴴ=1 := hu.2
  rw [half_star,half,half]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  congr 2
  have h : Commute U Uᴴ := hr.trans hl.symm
  exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left h)

theorem square_formula (U : Square d) :
    corrected U = (1-half U)+(1-half U)-(1-half U)*(1-half U) := by
  unfold corrected
  noncomm_ring

theorem corrected_normal (hu : U ∈ unitary (Square d)) :
    corrected U * (corrected U)ᴴ = (corrected U)ᴴ * corrected U := by
  have hc : Commute (half U) (half U)ᴴ := half_normal hu
  have hh := (hc.mul_left hc).mul_right (hc.mul_left hc)
  rw [corrected,conjTranspose_sub,conjTranspose_one,conjTranspose_mul]
  exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left hh)

theorem corrected_square (hu : U ∈ unitary (Square d)) :
    let A := (half U)ᴴ * half U
    (corrected U)ᴴ * corrected U = 1+(A+A)-(A*A+A*A+A*A) := by
  let T := half U
  let A := Tᴴ*T
  have h₁ : Tᴴ+T = A+A := half_sum hu
  have h₂ : T*Tᴴ = Tᴴ*T := half_normal hu
  have h₃ : Tᴴ*Tᴴ*(T*T) = A*A := by
    unfold A
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ T T,← h₂,Matrix.mul_assoc T Tᴴ T]
    rw [← Matrix.mul_assoc,h₂,← Matrix.mul_assoc]
  change (1-T*T)ᴴ * (1-T*T) = 1+(A+A)-(A*A+A*A+A*A)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul]
  calc
    _ = 1 - (T*T + Tᴴ*Tᴴ) + Tᴴ*Tᴴ*(T*T) := by noncomm_ring
    _ = 1 + (Tᴴ*T + T*Tᴴ) - (Tᴴ+T)*(Tᴴ+T) + A*A := by
      rw [h₃]
      noncomm_ring
    _ = _ := by rw [h₁,h₂]; change 1+(A+A)-(A+A)*(A+A)+A*A = _; noncomm_ring

theorem reflect_unitary (hp : IsProjection P) : reflect P ∈ unitary (Square d) := by
  have h : (reflect P)ᴴ = reflect P := by
    rw [reflect,conjTranspose_sub,conjTranspose_add,hp.hermitian,conjTranspose_one]
  have hh : reflect P * reflect P = 1 := by
    unfold reflect
    simp only [sub_mul,add_mul,mul_sub,mul_add,hp.idem,one_mul,mul_one]
    abel
  exact ⟨by rw [star_eq_conjTranspose,h,hh],by rw [star_eq_conjTranspose,h,hh]⟩

theorem half_reflect (P : Square d) : half (reflect P) = 1-P := by
  rw [half, reflect,show (1:Square d) - (P+P-1) = (2:ℂ) • (1-P) from by
    rw [two_smul]; abel,inv_smul_smul₀ (by norm_num)]

theorem corrected_reflect (hp : IsProjection P) : corrected (reflect P) = P := by
  rw [corrected,half_reflect,sub_mul,one_mul,mul_sub,hp.idem,mul_one]
  abel

end BoundaryDomains.Residual
