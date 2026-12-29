import Theoretical.Inverse.Phases.MonomialAct
import Theoretical.Inverse.Phases.RootsCharacter

/-! # A prescribed central phase in the exact number of subspaces -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable [Fintype K] [Finite E] {d : ℕ}

theorem monomial (g : E ≃ₗ[K] E) (w : Kˣ) (h : ∀ v, g v = w.val • v)
    (hw : orderOf w = m) (hk : Nat.Coprime m k) (ξ : unitary ℂ) (hξ : ξ^m = 1)
    (hd : Nat.card (Plane K E k) = d) :
    ∃ ρ : (E ≃ₗ[K] E) →* (Square d)ˣ,
      (∀ u, (ρ u).val ∈ unitary (Square d)) ∧ (ρ g).val = ξ.val • (1 : Square d) := by
  obtain ⟨χ,hχ⟩ := character_at w hw hk ξ hξ
  have : Finite (Submodule K E) := Finite.of_injective (fun S : Submodule K E =>
    (S : Set E)) SetLike.coe_injective
  let : Fintype (Plane K E k) := Fintype.ofFinite _
  let e : Plane K E k ≃ Fin d := Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card.symm.trans hd)
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  let ψ : (E ≃ₗ[K] E) →* Matrix (Plane K E k) (Plane K E k) ℂ :=
    ⟨⟨onPlanes k χ,planes_one χ⟩,planes_mul χ⟩
  let φ := (f.toRingEquiv.toRingHom.toMonoidHom.comp ψ).toHomUnits
  refine ⟨φ,?_,?_⟩
  · intro u
    change f (onPlanes k χ u) ∈ unitary (Square d)
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have he : star (f (onPlanes k χ u)) = f (star (onPlanes k χ u)) :=
      Matrix.conjTranspose_reindex e e _
    rw [he,← map_mul,Unitary.star_mul_self_of_mem (planes_unitary χ u),map_one]
  change f (onPlanes k χ g) = _
  rw [planes_scalar χ g w h,hχ,map_smul,map_one]

end BoundaryDomains.Phase
