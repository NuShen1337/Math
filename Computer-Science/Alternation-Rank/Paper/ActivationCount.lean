import Paper.ActivationValue
import Paper.ActivationModel
import Mathlib.Data.Fintype.Sigma

open scoped BigOperators

namespace NPOracle

variable {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool}

abbrev LocalCell (G : SignedDAG n) := Σ i : Fin n, Parent G i → Bool

noncomputable def cellHistory (c : LocalCell G) : History c.1 :=
  fun j => @dite Bool (G.pos c.1 j ∨ G.neg c.1 j) (Classical.propDecidable _)
    (fun h => c.2 ⟨j, h⟩) (fun _ => false)

noncomputable def localTrueCells (G : SignedDAG n) (F : System n) : Finset (LocalCell G) := by
  classical
  exact Finset.univ.filter (fun c => F c.1 (cellHistory c))

theorem local_cell_count (G : SignedDAG n) :
    Fintype.card (LocalCell G) = ∑ i : Fin n, 2 ^ Fintype.card (Parent G i) := by
  classical
  simp [LocalCell, Fintype.card_sigma, Fintype.card_bool]

private theorem agrees_on_parents {F : System n} (hF : Respects G F)
    (i : Fin n) (p q : History i) (h : ∀ j : Parent G i, p j.val = q j.val) :
    F i p ↔ F i q := by
  constructor
  · apply hF i p q
    exact fun j => ⟨fun hp ht => (h ⟨j, Or.inl hp⟩) ▸ ht,
      fun hn ht => (h ⟨j, Or.inr hn⟩).symm ▸ ht⟩
  · apply hF i q p
    exact fun j => ⟨fun hp ht => (h ⟨j, Or.inl hp⟩).symm ▸ ht,
      fun hn ht => (h ⟨j, Or.inr hn⟩) ▸ ht⟩

private theorem local_cell_true_iff {F : System n} (hF : Respects G F)
    (i : Fin n) (p : History i) :
    (⟨i, fun j => p j.val⟩ : LocalCell G) ∈ localTrueCells G F ↔ F i p := by
  classical
  unfold localTrueCells
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply agrees_on_parents hF
  intro j
  unfold cellHistory
  rw [dite_eq_left j.property]

private theorem activation_increases_cells {F H : System n}
    (hF : Respects G F) (h : Activation G F H) :
    (localTrueCells G F).card < (localTrueCells G H).card := by
  classical
  have hH := activation_respects_step hF h
  have hle := activation_extends h
  obtain ⟨x, i, hx, hxi, rfl⟩ := h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · unfold localTrueCells
    intro c hc
    obtain ⟨hmem, htrue⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hmem, hle c.1 (cellHistory c) htrue⟩
  · intro he
    let c : LocalCell G := ⟨i, fun j => history x i j.val⟩
    have hnew : c ∈ localTrueCells G (Activate G F x i) :=
      (local_cell_true_iff hH i (history x i)).mpr
        (Or.inr ⟨rfl, localLE_refl i (history x i)⟩)
    have hold := (local_cell_true_iff hF i (history x i)).mp (he.symm ▸ hnew)
    exact Bool.noConfusion (hxi.symm.trans ((hx i).mpr hold))

theorem counted_activation_cell_bound {F H : System n} {k : Nat}
    (h : CountedActivation G g F H k) (hF : Respects G F) :
    (localTrueCells G F).card + k ≤ (localTrueCells G H).card := by
  induction h with
  | refl => simp
  | @cons F J H k hs _ ih =>
    have hi := ih (activation_respects_step hF hs)
    have hlt := activation_increases_cells hF hs
    have hb : OutputChange g F J ≤ 1 := by unfold OutputChange; split <;> omega
    omega

/-- Every counted output change along canonical activation consumes one of the
local Boolean table entries indexed only by signed parents. -/
theorem activation_rank_capacity {a : Nat} (hr : IsRank G g (topSystem n) a) :
    a ≤ ∑ i : Fin n, 2 ^ Fintype.card (Parent G i) := by
  obtain ⟨H, _, hp⟩ := (activation_bottom_rank hr).1
  have hcount := counted_activation_cell_bound hp bottom_respects
  have hupper := (localTrueCells G H).card_le_univ
  rw [local_cell_count] at hupper
  omega

end NPOracle
