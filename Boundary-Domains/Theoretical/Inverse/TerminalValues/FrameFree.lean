import Statement.Inverse.TerminalValues.BaseEdges

/-! # All within-frame edges have distinct ends -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L H : Type} {F G : I → R} {b : ℝ}
variable {f : Frame I J} {M N : J → R} {Y : J → Bool → R} {v : I → R}
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

omit [Fintype I] in
theorem Frame.key_inj (f : Frame I J) (j : J) {p q : Prompt} {a b : Answer}
    (h : f.key j p a = f.key j q b) : p=q ∧ a=b := by
  unfold key at h
  split at h <;> split at h
  · exact ⟨by subst p q; rfl,(f.slots j).injective (Sum.inl.inj h)⟩
  · contradiction
  · contradiction
  · obtain ⟨he,hf⟩ := Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2
    exact ⟨congrArg Subtype.val he,hf⟩

omit [Fintype I] in
theorem diff_prompt {k : Contact} (hk : k ∈ contacts) : k.row ≠ k.column := by
  simp only [contacts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Frame.no_loop (f : Frame I J) (x : Label I J) : ¬ f.edge x x := by
  rintro (⟨i,k,he,rfl,h⟩|⟨j,p,a,b,he,rfl,h⟩|⟨j,p,a,i,hi,rfl,h⟩|⟨j,k,hk,s,t,u,rfl,h⟩)
  · exact he (Sum.inl.inj h)
  · exact he (f.key_inj _ h).2
  · unfold key at h
    split at h
    · exact (mem_sdiff.mp hi).2 (mem_map.mpr ⟨a,mem_univ _,Sum.inl.inj h⟩)
    · contradiction
  · exact diff_prompt hk (f.key_inj _ h).1

end BoundaryDomains.Free
