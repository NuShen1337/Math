import Paper.Bounds.PortCounting.MateIncidence

/-! # One matching edge per off-diagonal unit of weight -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Classical

variable {k : ℕ} {B : Block ℝ k k} {d : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}
  {G : Test (↥(labels w)) 2 21}

theorem matching_fibre (hs : ∀ i j, w i j = w j i)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (i j : Fin k) :
    ((matchingEdges G).filter fun e => rowPair e = (i,j)).card =
      if i < j then w i j else 0 := by
  let E : ℕ → Label k × Label k := fun l => (⟨i,⟨j,l⟩⟩,⟨j,⟨i,l⟩⟩)
  have hE : Function.Injective E := fun _ _ h => congrArg (fun e => e.1.2.2) h
  have he : (matchingEdges G).filter (fun e => rowPair e = (i,j)) =
      (range (if i < j then w i j else 0)).image E := by
    ext ⟨⟨a,b,l⟩,y⟩
    rw [mem_filter,edge_labels hs hG hf,mem_image]
    constructor
    · rintro ⟨⟨hx,h,rfl⟩,hh⟩
      change (a,b) = (i,j) at hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      change a < b at h
      refine ⟨l,mem_range.mpr ?_,rfl⟩
      rw [ite_eq_left h]
      exact (off_label h.ne).mp hx
    · rintro ⟨n,hn,he⟩
      have h := mem_range.mp hn
      split at h
      next hij =>
        change ((⟨i,⟨j,n⟩⟩,⟨j,⟨i,n⟩⟩) : Label k × Label k) = (⟨a,⟨b,l⟩⟩,y) at he
        rw [← (Prod.mk.inj he).1,← (Prod.mk.inj he).2]
        exact ⟨⟨(off_label hij.ne).mpr h,hij,rfl⟩,rfl⟩
      next => omega
  rw [he,card_image_of_injective _ hE,card_range]

theorem matching_sum (hs : ∀ i j, w i j = w j i)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) :
    (matchingEdges G).card = ∑ i, ∑ j, if i < j then w i j else 0 := by
  have h : (↑(matchingEdges G) : Set (Label k × Label k)).MapsTo rowPair
      (↑(univ : Finset (Fin k × Fin k))) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise h,Fintype.sum_prod_type]
  simp_rw [matching_fibre hs hG hf]

end BoundaryDomains.Bounds.Weighted
