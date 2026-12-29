import Paper.Bounds.PortCounting.MatchingNumber
import Paper.Bounds.Bridge.PortGraph

/-! # Active ports have exactly one hard neighbor and empty rows are isolated -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Classical

variable {k : ℕ} {B : Block ℝ k k} {d : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}
  {G : Test (↥(labels w)) 2 21}

theorem active_label (h₀ : ∀ i, w i i = 0) (x : ↥(labels w)) :
    (copies w x.val.1).Nonempty ↔ x.val.1 ≠ x.val.2.1 := by
  rcases x with ⟨⟨i,j,l⟩,hx⟩
  change (copies w i).Nonempty ↔ i ≠ j
  constructor
  · rintro h rfl
    have ht := (mem_sigma.mp hx).2
    change (⟨i,l⟩ : CopyIndex k) ∈ row w i at ht
    rw [row,ite_eq_left h] at ht
    simp [copies,h₀] at ht
  · intro h
    exact ⟨⟨j,l⟩,by simp [copies,(off_label h).mp hx]⟩

theorem hard_degree (h₀ : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (x : ↥(labels w)) :
    (hardNeighbors G x).card = if (copies w x.val.1).Nonempty then 1 else 0 := by
  by_cases hx : (copies w x.val.1).Nonempty
  · let y : ↥(labels w) := ⟨mate x.val,mate_mem hs x.property⟩
    have he : hardNeighbors G x = {y} := by
      ext v
      rw [hard_neighbor_iff hG hf,mem_singleton,and_iff_right ((active_label h₀ x).mp hx)]
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    rw [he,card_singleton,ite_eq_left hx]
  · have he : hardNeighbors G x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact hx ((active_label h₀ x).mpr ((hard_neighbor_iff hG hf x v).mp hv).1)
    rw [he,card_empty,ite_eq_right hx]

theorem zero_row (h₀ : ∀ i, w i i = 0)
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (x : ↥(labels w)) (he : ¬(copies w x.val.1).Nonempty) :
    G.adj x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hne,ha|⟨_,ha⟩⟩ := adjacent_iff.mp ((hG x y).mp hy)
  · have h : x.val.1 = x.val.2.1 := by
      by_contra hn
      exact he ((active_label h₀ x).mpr hn)
    exact hne (ha.trans ((mate_self_iff _).mpr h))
  · rcases linked_iff.mp ha with h|h
    · exact he ⟨_,((hx _).endpoints _ h).1⟩
    · exact he ⟨_,((hx _).endpoints _ h).2⟩

theorem hard_rows (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (x y : ↥(labels w)) (ha : y ∈ G.adj x) :
    G.fixed x y = true ↔ x.val.1 ≠ y.val.1 := by
  constructor
  · intro h
    obtain ⟨hne,hy⟩ := (hard_neighbor_iff hG hf x y).mp (mem_filter.mpr ⟨ha,h⟩)
    rw [hy]
    exact hne
  · intro hn
    have he := (adjacent_iff.mp ((hG x y).mp ha)).2.resolve_right (fun h => hn h.1.symm)
    exact (hf x y).mpr (by rw [he,same_mate])

theorem weighted_degrees (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (x : ↥(labels w)) :
    (G.adj x).card ≤ 21 ∧ (G.group x).card ≤ 2 ∧ (Bridge.soft G x).card ≤ 20 ∧
      (hardNeighbors G x).card = (if B x.val.1 x.val.1 < d then 1 else 0) ∧
      (G.adj x = ∅ ↔ B x.val.1 x.val.1 = d) := by
  obtain ⟨h₀,hs⟩ := symm_weights hb hw
  have h := copy_row hd hw x.val.1
  have ha : (copies w x.val.1).Nonempty ↔ B x.val.1 x.val.1 < d := by
    rw [← card_pos,← Nat.cast_pos (α := ℝ),h,sub_pos]
  have hn := hard_degree h₀ hs hG hf x
  refine ⟨G.degree x,G.size x,Port.soft_degree hx hG hf x,?_,?_⟩
  · simpa only [ha] using hn
  · constructor
    · intro hz
      rw [hardNeighbors,hz,filter_empty,card_empty] at hn
      have hnil : ¬(copies w x.val.1).Nonempty := by
        intro hh
        rw [ite_eq_left hh] at hn
        omega
      rw [not_nonempty_iff_eq_empty.mp hnil,card_empty,Nat.cast_zero] at h
      linarith
    · intro hz
      exact zero_row h₀ hx hG x (fun hh => (ha.mp hh).ne hz)

end BoundaryDomains.Bounds.Weighted
