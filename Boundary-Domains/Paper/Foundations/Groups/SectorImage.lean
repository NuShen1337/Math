import Theoretical.Foundations.FiniteImages.Sector
import Paper.Foundations.Groups.FiniteImage

/-! # One finite complex unitary assignment for each permitted phase -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix RankCost Forms LocalRepair

variable {G : Type} [Group G] [Finite G]

theorem central_sector (w : G) (hw : w ∈ Subgroup.center G)
    (ξ : unitary ℂ) (hξ : ξ ^ orderOf w = 1) :
    ∃ (d : ℕ) (_ : NeZero d) (ρ : G →* (Sq d)ˣ), (∀ g, (ρ g).val ∈ unitary (Sq d)) ∧
      (ρ w).val = ξ.val • (1 : Sq d) := by
  classical
  let : Fintype (OrbitSpace w) := Fintype.ofFinite _
  let d := Fintype.card (OrbitSpace w)
  let e : OrbitSpace w ≃ Fin d := Fintype.equivFin _
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  let ψ : G →* Matrix (OrbitSpace w) (OrbitSpace w) ℂ :=
    ⟨⟨sector w ξ,sector_one w ξ hξ⟩,sector_mul w ξ hξ⟩
  let φ := (f.toRingEquiv.toRingHom.toMonoidHom.comp ψ).toHomUnits
  refine ⟨d,⟨Fintype.card_pos.ne'⟩,φ,?_,?_⟩
  · intro g
    change f (sector w ξ g) ∈ unitary (Sq d)
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have he : star (f (sector w ξ g)) = f (star (sector w ξ g)) :=
      Matrix.conjTranspose_reindex e e _
    rw [he,← map_mul,Unitary.star_mul_self_of_mem (sector_unitary w ξ g),map_one]
  change f (sector w ξ w) = _
  rw [sector_central w ξ hξ hw,map_smul,map_one]

theorem word_val {d : ℕ} (X : Fin 3 → Root Order → (Sq d)ˣ) (w : List (Symbol Order)) :
    (readWord X w).val = (w.map fun a => (evaluate X a).val).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold readWord at *
    rw [List.map_cons,List.prod_cons,Units.val_mul,ih,List.map_cons,List.prod_cons]

theorem hom_cost {d : ℕ} (f : LocalTable Order →* (Sq d)ˣ) : mass f = 0 := by
  simp [mass,charge,gap]

theorem exact_phase (j : ℕ) (hj : 0 < j) (ξ : unitary ℂ) (hξ : ξ^(Order^j-1) = 1) :
    ∃ (d : ℕ) (_ : NeZero d) (T U V : Table d), Links T U V ∧
      T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Sq d) ∧ (U g).val ∈ unitary (Sq d) ∧
        (V g).val ∈ unitary (Sq d)) ∧ phase T U V = ξ.val • (1 : Sq d) := by
  obtain ⟨G,_,_,F,w,hl,hw,hc,ho⟩ := large_finite_image j hj
  obtain ⟨d,hd,ρ,hρ,hp⟩ := central_sector w hc ξ (ho.symm ▸ hξ)
  let S : Fin 3 → LocalTable Order →* (Sq d)ˣ := fun a => ρ.comp (F a)
  have hs (i : Fin 3) (x : Root Order) : S i (right Order x) = S (i+1) (left Order x) :=
    congrArg ρ (hl i x)
  refine ⟨d,hd,S 1,S 0,S 2,
    ⟨fun x => (hs 0 x).symm,fun x => (hs 2 x).symm,fun x => (hs 1 x).symm⟩,
    map_one _,map_one _,map_one _,?_,fun g => ⟨hρ _,hρ _,hρ _⟩,?_⟩
  · simp only [errorSum,hom_cost,zero_add]
  unfold phase
  rw [← word_val,left_roots S]
  change (readWord (fun i x => ρ (F i (left Order x))) (mainWord Order)).val = _
  rw [word_of_hom,hw,hp]

end BoundaryDomains.RootTable
