import Theoretical.Inverse.SoftFields.RealIsometry
import Theoretical.Foundations.Coefficients.Density
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Rational approximants of a real symmetry are exact symmetries -/

noncomputable section
namespace BoundaryDomains.Alignment

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem rational_symmetry {U : unitary (Square d)}
    (hu : ∀ i j, Coeff.real.admits (U.val i j)) (hs : U.valᴴ=U.val) :
    ∃ A : ℕ → Square d, Tendsto A atTop (𝓝 U.val) ∧
      ∀ᶠ n in atTop, A n ∈ unitary (Square d) ∧ ∀ i j, Coeff.rational.admits (A n i j) := by
  let P := (2:ℂ)⁻¹ • (1+U.val)
  have hh : U.val*U.val=1 := by
    conv_lhs => lhs; rw [← hs,← star_eq_conjTranspose]
    exact U.property.1
  have hc : P+P=1+U.val := by
    unfold P
    rw [← add_smul,show (2:ℂ)⁻¹+2⁻¹=1 by norm_num,one_smul]
  have hp : IsProjection P := by
    constructor
    · unfold P
      rw [conjTranspose_smul,conjTranspose_add,conjTranspose_one,hs]
      simp
    · calc
        _ = (2:ℂ)⁻¹ • (P+P) := by
          conv_lhs => rhs; unfold P
          rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one]
          congr 2
          unfold P
          rw [Matrix.smul_mul,Matrix.add_mul,hh,Matrix.one_mul,add_comm]
        _ = P := by rw [hc]
  have hm (i j) : Coeff.real.admits (P i j) := by
    have h₂ : Coeff.real.admits (2:ℂ) := by simp [Coeff.admits]
    exact Coeff.mul (Coeff.inv h₂)
      (Coeff.add (identity_field _ i j) (hu i j))
  obtain ⟨Q,hq,hv⟩ := rational_projection hp hm
  have he : P + P - 1 = U.val := by rw [hc]; abel
  refine ⟨fun n => Residual.reflect (Q n),?_,?_⟩
  · simpa only [Residual.reflect,he] using (hq.add hq).sub (tendsto_const_nhds (x:=(1:Square d)))
  filter_upwards [hv] with n h
  exact ⟨Residual.reflect_unitary h.1,Residual.reflection_field h.2.2⟩

end BoundaryDomains.Alignment
