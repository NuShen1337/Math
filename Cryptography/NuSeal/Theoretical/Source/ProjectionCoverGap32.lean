import Theoretical.Source.ProjectionCoverCounting
import Theoretical.Transfer.ProjectionListRounding

/-! # Factor-32 exact-cover gap from a concrete balanced projection game

This proves the reduction's global NO counting argument. The upstream premise
is ordinary low game value over deterministic labelings, not the desired
set-cover promise. The incidence and local certificates are constructed in
ProjectionCover, and list rounding is proved by independent-slot counting.
-/
namespace NuSeal.Exploration.ProjectionCover
open ProjectionListRounding

/-- A finite candidate set is embedded into L fixed slots. All padding uses
one public default label. This selection is only a soundness proof device. -/
noncomputable def candidateSlot {m L : Nat} (default : Fin m) (S : Finset (Fin m))
    (i : Fin L) : Fin m :=
  if hi : i.val<S.card then ((S.equivFin).symm ⟨i.val,hi⟩).val else default

theorem candidateSlot_covers {m L : Nat} (default : Fin m) (S : Finset (Fin m))
    (hS : S.card≤L) (x : Fin m) (hx : x∈S) :
    ∃ i : Fin L, candidateSlot default S i=x := by
  let j := S.equivFin ⟨x,hx⟩
  refine ⟨⟨j.val,j.isLt.trans_le hS⟩,?_⟩
  simp only [candidateSlot,dite_eq_left j.isLt]
  exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)

theorem smallEdges_subset_goodEdges {q m n E : Nat}
    (g : Game q q m n E) (F : Finset (Column q q m n))
    (defaultL : Fin m) (defaultR : Fin n)
    (hcover : ∀ e, CoversEdge g 128 e F) :
    smallEdges g F ⊆ goodEdges g.left g.right g.project
      (fun v => candidateSlot (L := 128) defaultL (leftCandidates F v))
      (fun w => candidateSlot (L := 128) defaultR (rightCandidates F w)) := by
  intro e he
  have hsmall := (Finset.mem_filter.mp he).2
  obtain ⟨x,y,hx,hy,hxy⟩ := small_edge_cover_decodes g e F hsmall (hcover e)
  obtain ⟨i,hi⟩ := candidateSlot_covers defaultL (leftCandidates F (g.left e))
    ((leftCandidates_card_le g F e).trans hsmall) x ((mem_leftCandidates F _ x).mpr hx)
  obtain ⟨j,hj⟩ := candidateSlot_covers defaultR (rightCandidates F (g.right e))
    ((rightCandidates_card_le g F e).trans hsmall) y ((mem_rightCandidates F _ y).mpr hy)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,i,j,by simpa [hi,hj] using hxy⟩

/-- A purported factor-32 cover forces a strategy accepting at least
1/(2*128²) of the edge occurrences. -/
theorem small_cover_forces_game_strategy {q m n E d : Nat}
    (g : Game q q m n E) (hbal : Balanced g d)
    (defaultL : Fin m) (defaultR : Fin n) (F : Finset (Column q q m n))
    (hF : F.card≤32*(q+q)) (hcover : ∀ e, CoversEdge g 128 e F) :
    ∃ labelL : Fin q → Fin m, ∃ labelR : Fin q → Fin n,
      E≤32768*(satisfiedEdges g.left g.right g.project labelL labelR).card := by
  obtain ⟨labelL,labelR,hround⟩ := exists_list_rounding (by decide : 0<128)
    g.left g.right g.project
    (fun v => candidateSlot defaultL (leftCandidates F v))
    (fun w => candidateSlot defaultR (rightCandidates F w))
  have hsub := Finset.card_le_card (smallEdges_subset_goodEdges g F defaultL defaultR hcover)
  have hhalf := at_least_half_edges_small g hbal F hF
  refine ⟨labelL,labelR,?_⟩
  norm_num at hround
  omega

/-- Strict ordinary-cover NO gap. Every covering family, whether or not exact,
must have more than 32 times the exact-YES threshold. -/
theorem low_value_cover_gap32 {q m n E d : Nat}
    (g : Game q q m n E) (hbal : Balanced g d)
    (defaultL : Fin m) (defaultR : Fin n)
    (hsound : ∀ labelL : Fin q → Fin m, ∀ labelR : Fin q → Fin n,
      32768*(satisfiedEdges g.left g.right g.project labelL labelR).card<E)
    (F : Finset (Column q q m n)) (hcover : ∀ e, CoversEdge g 128 e F) :
    32*(q+q)<F.card := by
  by_contra hF
  have hcard : F.card≤32*(q+q) := by omega
  obtain ⟨l,r,h⟩ := small_cover_forces_game_strategy g hbal defaultL defaultR F hcard hcover
  exact (not_lt_of_ge h) (hsound l r)

end NuSeal.Exploration.ProjectionCover

#print axioms NuSeal.Exploration.ProjectionCover.small_cover_forces_game_strategy
#print axioms NuSeal.Exploration.ProjectionCover.low_value_cover_gap32
