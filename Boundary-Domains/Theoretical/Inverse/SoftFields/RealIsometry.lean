import Theoretical.Foundations.Coefficients.Alignment

/-! # A real reflection fixes every column already matched -/

noncomputable section
namespace BoundaryDomains.Alignment

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ}

theorem real_step {u v : Fin d → ℂ}
    (hu : ∀ i, Coeff.real.admits (u i)) (hv : ∀ i, Coeff.real.admits (v i))
    (h : star u ⬝ᵥ u = star v ⬝ᵥ v) :
    ∃ U : unitary (Square d), (∀ i j, Coeff.real.admits (U.val i j)) ∧
      U.valᴴ = U.val ∧ U.val *ᵥ u = v ∧
      ∀ z, star u ⬝ᵥ z = star v ⬝ᵥ z → U.val *ᵥ z = z := by
  by_cases e : u = v
  · exact ⟨1,identity_field _,conjTranspose_one,(one_mulVec _).trans e,fun z _ => one_mulVec _⟩
  let w := u-v
  let b := star w ⬝ᵥ u
  have hw (i) : Coeff.real.admits (w i) := Coeff.sub (hu i) (hv i)
  have hb : Coeff.real.admits b := by
    obtain ⟨K,hk⟩ := Coeff.subfield .real
    rw [← hk]
    exact K.sum_mem fun i _ => (hk _).mpr (Coeff.mul (Coeff.conj (hw i)) (hu i))
  have hn : b ≠ 0 := by
    intro he
    have hh : star w ⬝ᵥ w = b + star b := denominator h
    rw [he,star_zero,add_zero] at hh
    exact e (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hh))
  refine ⟨⟨_,reflection_unitary hn (denominator h)⟩,reflection_field hw hb,?_,?_,?_⟩
  · have hh : star b = b := by
      change b.im = 0 at hb
      apply Complex.ext <;> simp [hb]
    change ((1 : Square d) - b⁻¹ • vecMulVec w (star w))ᴴ = _
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,conjTranspose_vecMulVec,
      star_star,star_inv₀,hh]
  · rw [reflection_move,inv_mul_cancel₀ hn,one_smul,sub_sub_cancel]
  · intro z hz
    rw [reflection_move,star_sub,sub_dotProduct,hz,sub_self,mul_zero,zero_smul,sub_zero]

end BoundaryDomains.Alignment
