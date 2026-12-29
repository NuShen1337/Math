import Paper.Foundations.Costs.UnitaryCost
import Theoretical.Foundations.Tables.Edge
import Theoretical.Foundations.SingleCharge.EdgeOrientation

/-! # The half residual can change the optimum on a single edge -/

noncomputable section
namespace BoundaryDomains.Residual

open Matrix
open scoped Classical Matrix.Norms.L2Operator

theorem normalized_example :
    let u : ℂ := ⟨-3/5,4/5⟩
    let U : Square 1 := u • 1
    U ∈ unitary (Square 1) ∧ ‖half U‖^2 = 4/5 ∧
      ‖corrected U * corrected U‖ = 17/25 := by
  let u : ℂ := ⟨-3/5,4/5⟩
  let x : ℂ := ⟨4/5,-2/5⟩
  let b : ℂ := ⟨13/25,16/25⟩
  have hu : star u * u = 1 := by
    apply Complex.ext <;> norm_num [u,Complex.mul_re,Complex.mul_im]
  have hx : (2:ℂ)⁻¹ * (1-u) = x := by
    apply Complex.ext <;> norm_num [x,u,Complex.mul_re,Complex.mul_im]
  have hb : 1-x*x = b := by
    apply Complex.ext <;> norm_num [x,b,Complex.mul_re,Complex.mul_im]
  have he : half (u • (1 : Square 1)) = x • (1 : Square 1) := by
    rw [half,← hx,mul_smul,sub_smul,one_smul]
  have hf : corrected (u • (1 : Square 1)) = b • (1 : Square 1) := by
    rw [corrected,he,← hb,sub_smul,one_smul,mul_smul,smul_mul_assoc,mul_smul_comm,one_mul]
  have hxx : ‖x‖ ^ 2 = (4/5 : ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [x]
  have hbb : ‖b‖ ^ 2 = (17/25 : ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [b]
  change u • (1 : Square 1) ∈ unitary (Square 1) ∧ _
  constructor
  · constructor
    · rw [star_smul,star_one,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,hu,one_smul]
    · rw [star_smul,star_one,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,
        mul_comm u,hu,one_smul]
  · change ‖half (u • (1 : Square 1))‖^2 = 4/5 ∧
      ‖corrected (u • (1 : Square 1)) * corrected (u • (1 : Square 1))‖ = 17/25
    rw [he,hf,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,norm_smul,norm_smul,
      norm_one,mul_one,mul_one,norm_mul,← sq,hxx,hbb]
    exact ⟨rfl,rfl⟩

theorem normalization_gap :
    let E := fun x y : Bool => x = false ∧ y = true
    IsLeast (prices .complex E true 1 (9/10)) 1 ∧
      IsLeast (prices .complex E false 1 (9/10)) 0 := by
  let E := fun x y : Bool => x = false ∧ y = true
  have he : ∀ x y, (⊤ : SimpleGraph Bool).Adj x y ↔ E x y ∨ E y x := by
    intro x y
    cases x <;> cases y <;> decide
  have ho : optimum .complex E 1 (9/10) = 1 := by
    rw [show optimum .complex E 1 (9/10) =
        optimum .complex (⊤ : SimpleGraph Bool).Adj 1 (9/10) by
      simp only [optimum,scores,Pricing.same_fits he]]
    exact single_edge _ (by decide) (by norm_num) (by norm_num)
  constructor
  · have h := unitary_cost (d := 1) (z := 9/10) E (by decide) (by norm_num)
    rw [ho] at h
    norm_num at h
    exact h
  · let U : Square 1 := (⟨-3/5,4/5⟩ : ℂ) • 1
    have h : U ∈ unitary (Square 1) ∧ ‖half U‖^2 = 4/5 ∧
        ‖corrected U * corrected U‖ = 17/25 := normalized_example
    have hv : badCount (half U) (9/10) = 0 := badCount_zero (by nlinarith [h.2.1])
    have hl : badCount (corrected U * corrected U) (9/10) = 0 :=
      badCount_zero (by rw [h.2.2]; norm_num)
    constructor
    · refine ⟨fun _ => U, fun _ => h.1, fun _ _ _ => trivial, ?_⟩
      simp [loss,vertex,hv,hl]
    · rintro _ ⟨_,_,_,rfl⟩
      positivity

end BoundaryDomains.Residual
