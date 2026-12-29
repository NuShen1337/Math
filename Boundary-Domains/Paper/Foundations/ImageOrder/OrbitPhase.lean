import Statement.Foundations.ImageOrder.GeneratingOrder
import Theoretical.Foundations.ImageOrder.OrbitMultiplicity
import Paper.Foundations.ImageOrder.GeneratedClock
import Paper.Foundations.Groups.SectorImage

/-! # The phase assignment at the actual order of its central sector -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix

theorem RegularOrder.capacity {j d : ℕ} (h : RegularOrder j d) :
    d * (Order^j-1) ≤ (Order^j)^(36*(Order^j-1)^2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he,hb⟩ := h
  exact he.trans_le hb

theorem measured_phase (j : ℕ) (hj : 0 < j) (ξ : unitary ℂ) (hξ : ξ^(Order^j-1) = 1) :
    ∃ (d : ℕ) (_ : NeZero d) (T U V : Table d), RegularOrder j d ∧ Links T U V ∧
      T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Sq d) ∧ (U g).val ∈ unitary (Sq d) ∧
        (V g).val ∈ unitary (Sq d)) ∧ phase T U V = ξ.val • (1 : Sq d) := by
  let : Fact Order.Prime := ⟨characteristic_prime⟩
  obtain ⟨G,_,_,F,w,hl,hw,hc,ho,hg,hcard⟩ := generated_clock Order j hj
  obtain ⟨d,hd,ρ,hsize,hρ,hp⟩ := sector_multiplicity w hc ξ (ho.symm ▸ hξ)
  let S : Fin 3 → LocalTable Order →* (Sq d)ˣ := fun a => ρ.comp (F a)
  have hs (i : Fin 3) (x : Root Order) : S i (right Order x) = S (i+1) (left Order x) :=
    congrArg ρ (hl i x)
  rw [ho] at hsize
  refine ⟨d,hd,S 1,S 0,S 2,
    ⟨G,inferInstance,inferInstance,F,w,hl,hw,hc,ho,hg,hsize,hcard⟩,
    ⟨fun x => (hs 0 x).symm,fun x => (hs 2 x).symm,fun x => (hs 1 x).symm⟩,
    map_one _,map_one _,map_one _,?_,fun g => ⟨hρ _,hρ _,hρ _⟩,?_⟩
  · simp only [errorSum,hom_cost,zero_add]
  unfold phase
  rw [← word_val,left_roots S]
  change (readWord (fun i x => ρ (F i (left Order x))) (mainWord Order)).val = _
  rw [word_of_hom,hw,hp]

end BoundaryDomains.RootTable
