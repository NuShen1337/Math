import Theoretical.Bounds.Expansion.GoodDraw
import Theoretical.Bounds.Expansion.Links
import Theoretical.Bounds.Expansion.Expansion

/-! # Simple expanders with degree twenty at every order -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset Equiv
open scoped Classical

variable {a b s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {α : Type} [Fintype α] [LinearOrder α] {π : Draw α}

theorem outside_count {π : Draw ι}
    (h : ∀ b, 1 ≤ b → 2*b ≤ Fintype.card ι → π ∉ failures ι b)
    (U : Finset ι) (hu : 2*U.card ≤ Fintype.card ι) :
    U.card ≤ 10 * (outside π U).card := by
  by_contra! hn
  have hm : (outside π U).card ≤ U.card/10 := by omega
  obtain ⟨T,hT,ht,he⟩ := exists_subsuperset_card_eq (subset_univ _) hm
    (show U.card/10 ≤ (univ : Finset ι).card from by rw [card_univ]; omega)
  refine h U.card (by omega) hu (mem_biUnion.mpr
    ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht,he⟩,?_⟩⟩)
  apply Fintype.mem_piFinset.mpr
  intro j
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro v hv
  by_cases hx : v ∈ U
  · exact mem_union_left _ hx
  · exact mem_union_right _ (hT (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hv⟩,hx⟩))

theorem internal_graph (α : Type) [Fintype α] [LinearOrder α] :
    ∃ T : Finset (α × α), (∀ e ∈ T, e.1 < e.2) ∧ Expansion univ T (1/10) 20 := by
  obtain ⟨π,hπ⟩ := good_draw α
  refine ⟨links π,fun _ h => (mem_filter.mp h).2,by norm_num,by norm_num,
    fun _ _ => ⟨mem_univ _,mem_univ _⟩,fun i _ => link_degree π i,?_⟩
  intro U _ hu
  rw [card_univ] at hu
  have h : (U.card:ℝ) ≤ 10*((outside π U).card : ℝ) := by
    exact_mod_cast outside_count hπ U hu
  exact le_trans (by linarith) (link_cut π U)

end BoundaryDomains.Bounds.Expanders
