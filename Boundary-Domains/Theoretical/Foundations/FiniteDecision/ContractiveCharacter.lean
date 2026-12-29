import Statement.Foundations.FiniteDecision.ElevenData
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Module.Completion

/-! # A contractive character on a commutative operator range -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open UniformSpace WeakDual
open scoped IsMulCommutative

theorem character_bound {A B : Type} [Ring A] [Algebra ℂ A] [IsMulCommutative A]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [Nontrivial B]
    (φ : A →ₐ[ℂ] B) : ∃ χ : A →ₐ[ℂ] ℂ, ∀ x, ‖χ x‖ ≤ ‖φ x‖ := by
  let S := φ.range
  let _ : NormedCommRing S :=
    { (inferInstance : NormedRing S) with
      mul_comm := by
        rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
        exact Subtype.ext ((map_mul φ a b).symm.trans
          ((congrArg φ (mul_comm a b)).trans (map_mul φ b a))) }
  let j : S →ₐ[ℂ] Completion S :=
    { Completion.coeRingHom with commutes' := fun _ => rfl }
  have : Nontrivial (Completion S) := by
    refine ⟨j 1,j 0,fun he => one_ne_zero (α := S) ?_⟩
    exact Completion.coe_injective S he
  let χ := CharacterSpace.equivAlgHom (Classical.choice
    (inferInstance : Nonempty (characterSpace ℂ (Completion S))))
  refine ⟨χ.comp (j.comp φ.rangeRestrict),fun x => ?_⟩
  have hn : ‖(1 : Completion S)‖ = 1 := by
    rw [← map_one j]
    exact (Completion.norm_coe (1 : S)).trans (norm_one (α := B))
  have h := AlgHom.norm_apply_le_self_mul_norm_one χ (j (φ.rangeRestrict x))
  rw [hn,mul_one] at h
  exact h.trans_eq (Completion.norm_coe (φ.rangeRestrict x))

end BoundaryDomains.FiniteTest
