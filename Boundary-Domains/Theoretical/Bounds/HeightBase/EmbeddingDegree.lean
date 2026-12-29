import Theoretical.Bounds.Heights.HeightEmbeddings

/-! # The degree counts the extensions of each fixed complex embedding -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L]

theorem extension_count (φ : K →+* ℂ) :
    (univ.filter fun ψ : L →+* ℂ => ψ.comp (algebraMap K L) = φ).card = finrank K L := by
  let : Algebra K ℂ := φ.toAlgebra
  let e : {ψ : L →+* ℂ // ψ.comp (algebraMap K L) = φ} ≃ (L →ₐ[K] ℂ) := {
    toFun := fun ψ => ⟨ψ.1,fun x => DFunLike.congr_fun ψ.2 x⟩
    invFun := fun θ => ⟨θ.toRingHom,RingHom.ext (fun x => θ.commutes x)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype,Fintype.card_congr e,AlgHom.card]

theorem extension_product (f : (K →+* ℂ) → ℝ) :
    (∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L))) = (∏ φ, f φ) ^ finrank K L := by
  let r := fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)
  rw [← prod_fiberwise univ r (fun ψ => f (r ψ)),← prod_pow]
  refine prod_congr rfl fun φ _ => ?_
  have he (ψ : L →+* ℂ) (hψ : ψ ∈ univ.filter fun ψ => r ψ = φ) :
      f (r ψ) = f φ := congrArg f (mem_filter.mp hψ).2
  rw [prod_congr rfl he,prod_const,extension_count]

end BoundaryDomains.Bounds.LogPotential
