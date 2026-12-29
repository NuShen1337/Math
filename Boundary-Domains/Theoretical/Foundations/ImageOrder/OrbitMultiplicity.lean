import Theoretical.Foundations.FiniteImages.Sector

/-! # The central sector has one degree of freedom on each orbit -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms Matrix RankCost

variable {G : Type} [Group G] [Finite G]

theorem sector_multiplicity (w : G) (hw : w ∈ Subgroup.center G)
    (ξ : unitary ℂ) (hξ : ξ ^ orderOf w = 1) :
    ∃ (d : ℕ) (_ : NeZero d) (ρ : G →* (Sq d)ˣ),
      d * orderOf w = Nat.card G ∧ (∀ g, (ρ g).val ∈ unitary (Sq d)) ∧
      (ρ w).val = ξ.val • (1 : Sq d) := by
  classical
  let : Fintype (OrbitSpace w) := Fintype.ofFinite _
  let d := Fintype.card (OrbitSpace w)
  let e : OrbitSpace w ≃ Fin d := Fintype.equivFin _
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  let ψ : G →* Matrix (OrbitSpace w) (OrbitSpace w) ℂ :=
    ⟨⟨sector w ξ,sector_one w ξ hξ⟩,sector_mul w ξ hξ⟩
  let φ := (f.toRingEquiv.toRingHom.toMonoidHom.comp ψ).toHomUnits
  refine ⟨d,⟨Fintype.card_pos.ne'⟩,φ,?_,?_,?_⟩
  · change Fintype.card (OrbitSpace w) * orderOf w = _
    rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers]
    exact (Subgroup.zpowers w).index_mul_card
  · intro g
    change f (sector w ξ g) ∈ unitary (Sq d)
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have he : star (f (sector w ξ g)) = f (star (sector w ξ g)) :=
      Matrix.conjTranspose_reindex e e _
    rw [he,← map_mul,Unitary.star_mul_self_of_mem (sector_unitary w ξ g),map_one]
  change f (sector w ξ w) = _
  rw [sector_central w ξ hξ hw,map_smul,map_one]

end BoundaryDomains.RootTable
