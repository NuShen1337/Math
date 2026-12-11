import MathlibImports

/-! # Finite independent-slot rounding for projection-game lists

Every vertex independently receives a uniformly chosen list slot. This file
counts the finite sample space directly: each compatible edge has at least
one pair of successful endpoint slots, hence at least a `1 / L²` fraction of
successful samples. Finite double counting and maximization yield one global
deterministic labeling, without probability axioms or a postulated rounding
bound.
-/
namespace NuSeal.Exploration.ProjectionListRounding
open scoped BigOperators

/-- Uniform slot functions take a prescribed value at one coordinate exactly
`L^(a-1)` times. This is the finite independence calculation. -/
theorem coordinate_fiber_card {a L : Nat} (v : Fin a) (i : Fin L) :
    ((Finset.univ : Finset (Fin a → Fin L)).filter (fun f => f v = i)).card =
      L ^ (a - 1) := by
  simpa using Fintype.card_filter_piFinset_const_eq_of_mem
    (ι := Fin a) (Finset.univ : Finset (Fin L)) v (Finset.mem_univ i)

/-- The full sample space chooses a slot separately for each vertex on each
side. The product ensures independence even when the vertex counts coincide. -/
abbrev SlotChoice (a b L : Nat) := (Fin a → Fin L) × (Fin b → Fin L)

@[simp] theorem slotChoice_card (a b L : Nat) :
    Fintype.card (SlotChoice a b L) = L ^ a * L ^ b := by
  simp [SlotChoice]

/-- Fixing one slot at each endpoint leaves the other choices unrestricted. -/
theorem endpoint_fiber_card {a b L : Nat} (v : Fin a) (w : Fin b)
    (i j : Fin L) :
    ((Finset.univ : Finset (SlotChoice a b L)).filter
      (fun s => s.1 v = i ∧ s.2 w = j)).card = L ^ (a - 1) * L ^ (b - 1) := by
  have heq : ((Finset.univ : Finset (SlotChoice a b L)).filter
      (fun s => s.1 v = i ∧ s.2 w = j)) =
      (((Finset.univ : Finset (Fin a → Fin L)).filter (fun f => f v = i)) ×ˢ
       ((Finset.univ : Finset (Fin b → Fin L)).filter (fun f => f w = j))) := by
    ext s
    simp
  rw [heq, Finset.card_product, coordinate_fiber_card, coordinate_fiber_card]

/-- The whole independent sample space has exactly `L²` times as many points
as any prescribed pair of endpoint slots. -/
theorem sample_card_eq_sq_mul_fiber {a b L : Nat} (v : Fin a) (w : Fin b) :
    Fintype.card (SlotChoice a b L) = L ^ 2 * (L ^ (a - 1) * L ^ (b - 1)) := by
  have ha : a = (a - 1) + 1 := by have := v.isLt; omega
  have hb : b = (b - 1) + 1 := by have := w.isLt; omega
  rw [slotChoice_card]
  calc
    L ^ a * L ^ b = (L ^ (a - 1) * L) * (L ^ (b - 1) * L) := by
      conv_lhs => rw [ha, hb]
      simp only [pow_succ]
    _ = L ^ 2 * (L ^ (a - 1) * L ^ (b - 1)) := by ring

/-- A purely finite averaging lemma. An event that occurs in at least a
`1/k` fraction of the samples on every good index admits one sample satisfying
at least a `1/k` fraction of all good indices. -/
theorem exists_sample_of_count_bound {Edge Sample : Type*}
    [Fintype Edge] [Fintype Sample] [Nonempty Sample]
    (good : Finset Edge) (holds : Edge → Sample → Prop)
    [∀ e s, Decidable (holds e s)] (k : Nat)
    (hbound : ∀ e ∈ good,
      Fintype.card Sample ≤ k * ((Finset.univ : Finset Sample).filter (holds e)).card) :
    ∃ s : Sample, good.card ≤
      k * ((Finset.univ : Finset Edge).filter (fun e => holds e s)).card := by
  classical
  let score : Sample → Nat := fun s => (good.filter (fun e => holds e s)).card
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset Sample) score
    Finset.univ_nonempty
  have havg : good.card * Fintype.card Sample ≤
      k * (Fintype.card Sample * score s) := by
    calc
      good.card * Fintype.card Sample = ∑ e ∈ good, Fintype.card Sample := by simp
      _ ≤ ∑ e ∈ good, k * ((Finset.univ : Finset Sample).filter (holds e)).card :=
        Finset.sum_le_sum hbound
      _ = k * ∑ t : Sample, score t := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [score, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ k * (Fintype.card Sample * score s) := by
        apply Nat.mul_le_mul_left
        calc
          (∑ t : Sample, score t) ≤ ∑ _t : Sample, score s :=
            Finset.sum_le_sum (fun t ht => hs t ht)
          _ = Fintype.card Sample * score s := by simp
  have hcancel : good.card ≤ k * score s := by
    have hp : 0 < Fintype.card Sample := Fintype.card_pos
    have h := havg
    have heq : k * (Fintype.card Sample * score s) =
        (k * score s) * Fintype.card Sample := by ring
    rw [heq] at h
    exact Nat.le_of_mul_le_mul_right h hp
  refine ⟨s, hcancel.trans (Nat.mul_le_mul_left k ?_)⟩
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ good))

/-- Edges with at least one compatible pair among their endpoint lists.
Repeated entries in the lists are allowed. -/
def goodEdges {a b m n E L : Nat}
    (left : Fin E → Fin a) (right : Fin E → Fin b)
    (project : Fin E → Fin n → Fin m)
    (selectL : Fin a → Fin L → Fin m) (selectR : Fin b → Fin L → Fin n) :
    Finset (Fin E) :=
  Finset.univ.filter (fun e => ∃ i j : Fin L,
    project e (selectR (right e) j) = selectL (left e) i)

/-- The ordinary satisfied-edge set of a deterministic labeling. -/
def satisfiedEdges {a b m n E : Nat}
    (left : Fin E → Fin a) (right : Fin E → Fin b)
    (project : Fin E → Fin n → Fin m)
    (labelL : Fin a → Fin m) (labelR : Fin b → Fin n) : Finset (Fin E) :=
  Finset.univ.filter (fun e => project e (labelR (right e)) = labelL (left e))

/-- One successful pair of endpoint slots supplies at least a `1/L²`
fraction of the independent global slot choices. -/
theorem good_edge_sample_bound {a b m n E L : Nat}
    (left : Fin E → Fin a) (right : Fin E → Fin b)
    (project : Fin E → Fin n → Fin m)
    (selectL : Fin a → Fin L → Fin m) (selectR : Fin b → Fin L → Fin n)
    (e : Fin E) (he : e ∈ goodEdges left right project selectL selectR) :
    Fintype.card (SlotChoice a b L) ≤ L ^ 2 *
      ((Finset.univ : Finset (SlotChoice a b L)).filter (fun s =>
        project e (selectR (right e) (s.2 (right e))) =
          selectL (left e) (s.1 (left e)))).card := by
  obtain ⟨i, j, hij⟩ := (Finset.mem_filter.mp he).2
  have hsub : ((Finset.univ : Finset (SlotChoice a b L)).filter
      (fun s => s.1 (left e) = i ∧ s.2 (right e) = j)) ⊆
      ((Finset.univ : Finset (SlotChoice a b L)).filter (fun s =>
        project e (selectR (right e) (s.2 (right e))) =
          selectL (left e) (s.1 (left e)))) := by
    intro s hs
    have hslots := (Finset.mem_filter.mp hs).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ s, by simpa [hslots.1, hslots.2] using hij⟩
  calc
    Fintype.card (SlotChoice a b L) =
        L ^ 2 * (L ^ (a - 1) * L ^ (b - 1)) :=
      sample_card_eq_sq_mul_fiber (left e) (right e)
    _ = L ^ 2 * ((Finset.univ : Finset (SlotChoice a b L)).filter
        (fun s => s.1 (left e) = i ∧ s.2 (right e) = j)).card := by
      rw [endpoint_fiber_card]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

/-- The rounded labels can be taken from the supplied lists at every vertex.
This stronger slot-form theorem explicitly returns the chosen list positions. -/
theorem exists_rounding_slots {a b m n E L : Nat} (hL : 0 < L)
    (left : Fin E → Fin a) (right : Fin E → Fin b)
    (project : Fin E → Fin n → Fin m)
    (selectL : Fin a → Fin L → Fin m) (selectR : Fin b → Fin L → Fin n) :
    ∃ slotL : Fin a → Fin L, ∃ slotR : Fin b → Fin L,
      (goodEdges left right project selectL selectR).card ≤ L ^ 2 *
        (satisfiedEdges left right project
          (fun v => selectL v (slotL v)) (fun w => selectR w (slotR w))).card := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨s, hs⟩ := exists_sample_of_count_bound
    (goodEdges left right project selectL selectR)
    (fun e (s : SlotChoice a b L) =>
      project e (selectR (right e) (s.2 (right e))) =
        selectL (left e) (s.1 (left e))) (L ^ 2)
    (fun e he => good_edge_sample_bound left right project selectL selectR e he)
  exact ⟨s.1, s.2, hs⟩

/-- Finite list rounding: one deterministic global labeling satisfies at least
`|good| / L²` edges. The natural-number inequality avoids division and is valid
for empty vertex or edge sets as well. -/
theorem exists_list_rounding {a b m n E L : Nat} (hL : 0 < L)
    (left : Fin E → Fin a) (right : Fin E → Fin b)
    (project : Fin E → Fin n → Fin m)
    (selectL : Fin a → Fin L → Fin m) (selectR : Fin b → Fin L → Fin n) :
    ∃ labelL : Fin a → Fin m, ∃ labelR : Fin b → Fin n,
      (goodEdges left right project selectL selectR).card ≤ L ^ 2 *
        (satisfiedEdges left right project labelL labelR).card := by
  obtain ⟨slotL, slotR, hs⟩ := exists_rounding_slots hL
    left right project selectL selectR
  exact ⟨fun v => selectL v (slotL v), fun w => selectR w (slotR w), hs⟩

/-- A deterministic game soundness bound transfers to compatible-list edges
with the proved `L²` loss. The only hypothesis is the original game bound. -/
theorem goodEdges_card_le_of_soundness {a b m n E L q : Nat} (hL : 0 < L)
    (left : Fin E → Fin a) (right : Fin E → Fin b)
    (project : Fin E → Fin n → Fin m)
    (selectL : Fin a → Fin L → Fin m) (selectR : Fin b → Fin L → Fin n)
    (hsound : ∀ labelL : Fin a → Fin m, ∀ labelR : Fin b → Fin n,
      (satisfiedEdges left right project labelL labelR).card ≤ q) :
    (goodEdges left right project selectL selectR).card ≤ L ^ 2 * q := by
  obtain ⟨labelL, labelR, hround⟩ := exists_list_rounding hL
    left right project selectL selectR
  exact hround.trans (Nat.mul_le_mul_left _ (hsound labelL labelR))

end NuSeal.Exploration.ProjectionListRounding

#print axioms NuSeal.Exploration.ProjectionListRounding.exists_list_rounding
#print axioms NuSeal.Exploration.ProjectionListRounding.goodEdges_card_le_of_soundness
