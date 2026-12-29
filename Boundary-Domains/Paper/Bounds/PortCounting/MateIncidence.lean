import Statement.Bounds.PortCounting.MatchingData
import Paper.Bounds.Weights.CopyGraph

/-! # The unique possible hard neighbor of each port -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Classical

variable {k : ℕ} {B : Block ℝ k k} {d : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}
  {G : Test (↥(labels w)) 2 21}

theorem mate_self_iff (x : Label k) : mate x = x ↔ x.1 = x.2.1 := by
  rcases x with ⟨i,j,l⟩
  change mate ⟨i,⟨j,l⟩⟩ = ⟨i,⟨j,l⟩⟩ ↔ i = j
  constructor
  · intro he
    exact (congrArg Sigma.fst he).symm
  · rintro rfl
    rfl

theorem off_label {i j : Fin k} {l : ℕ} (hij : i ≠ j) :
    (⟨i,⟨j,l⟩⟩ : Label k) ∈ labels w ↔ l < w i j := by
  constructor
  · intro hx
    have h := (mem_sigma.mp hx).2
    change (⟨j,l⟩ : CopyIndex k) ∈ row w i at h
    rw [row] at h
    split at h
    · simpa [copies] using h
    · exact (hij (congrArg Sigma.fst (mem_singleton.mp h)).symm).elim
  · intro hl
    exact in_labels (by simp [copies,hl])

theorem mate_mem (hs : ∀ i j, w i j = w j i) {x : Label k} (hx : x ∈ labels w) :
    mate x ∈ labels w := by
  by_cases h : x.1 = x.2.1
  · rwa [(mate_self_iff x).mpr h]
  rcases x with ⟨i,j,l⟩
  change i ≠ j at h
  exact (off_label h.symm).mpr ((hs i j) ▸ (off_label h).mp hx)

theorem hard_neighbor_iff
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (x y : ↥(labels w)) :
    y ∈ hardNeighbors G x ↔ x.val.1 ≠ x.val.2.1 ∧ y.val = mate x.val := by
  rw [hardNeighbors,mem_filter,hG,hf,adjacent_iff]
  constructor
  · rintro ⟨⟨hne,_⟩,he⟩
    have h : y.val ∈ matched x.val := by rw [he]; exact mem_insert_self _ _
    have h' := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)
    exact ⟨fun hh => hne (h'.trans ((mate_self_iff _).mpr hh)),h'⟩
  · rintro ⟨h,he⟩
    rw [he]
    exact ⟨⟨mt (mate_self_iff _).mp h,Or.inl rfl⟩,same_mate _⟩

theorem edge_labels (hs : ∀ i j, w i j = w j i)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (x y : Label k) :
    (x,y) ∈ matchingEdges G ↔ x ∈ labels w ∧ x.1 < x.2.1 ∧ y = mate x := by
  rw [matchingEdges,mem_image]
  constructor
  · rintro ⟨⟨u,v⟩,hu,h⟩
    change (u.val,v.val) = (x,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have hh := (mem_filter.mp hu).2
    have hv := ((hard_neighbor_iff hG hf u v).mp hh.1).2
    exact ⟨u.property,by simpa only [hv,mate] using hh.2,hv⟩
  · rintro ⟨hx,h,rfl⟩
    refine ⟨(⟨x,hx⟩,⟨mate x,mate_mem hs hx⟩),mem_filter.mpr ⟨mem_univ _,?_,h⟩,rfl⟩
    exact (hard_neighbor_iff hG hf _ _).mpr ⟨h.ne,rfl⟩

end BoundaryDomains.Bounds.Weighted
