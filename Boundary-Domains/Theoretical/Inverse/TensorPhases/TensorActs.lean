import Statement.Inverse.Phases.RealizationData
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Combining two unitary actions before evaluating the polynomial -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

open scoped Kronecker

theorem tensor_rep (d e : ℕ) :
    ∃ ρ : (Square d)ˣ × (Square e)ˣ →* (Square (d*e))ˣ,
      (∀ (a : (Square d)ˣ) (b : (Square e)ˣ), a.val ∈ unitary (Square d) → b.val ∈ unitary (Square e) →
        (ρ (a,b)).val ∈ unitary (Square (d*e))) ∧
      ∀ (a : (Square d)ˣ) (b : (Square e)ˣ) (x y : ℂ), a.val = x • (1 : Square d) → b.val = y • (1 : Square e) →
        (ρ (a,b)).val = (x*y) • (1 : Square (d*e)) := by
  let r : Fin d × Fin e ≃ Fin (d*e) := finProdFinEquiv
  let f := Matrix.reindexAlgEquiv ℂ ℂ r
  let ψ : (Square d)ˣ × (Square e)ˣ →* Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
    ⟨⟨fun u => u.1.val ⊗ₖ u.2.val,one_kronecker_one⟩,
      fun a b => mul_kronecker_mul a.1.val b.1.val a.2.val b.2.val⟩
  refine ⟨(f.toRingEquiv.toRingHom.toMonoidHom.comp ψ).toHomUnits,?_,?_⟩
  · intro a b ha hb
    change f (a.val ⊗ₖ b.val) ∈ unitary (Square (d*e))
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have he : star (f (a.val ⊗ₖ b.val)) = f (star (a.val ⊗ₖ b.val)) :=
      Matrix.conjTranspose_reindex r r _
    rw [he,← map_mul,Unitary.star_mul_self_of_mem (kronecker_mem_unitary ha hb),map_one]
  intro a b x y ha hb
  change f (a.val ⊗ₖ b.val) = _
  rw [ha,hb,smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul,map_smul,map_one]

end BoundaryDomains.Phase
