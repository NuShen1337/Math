import Theoretical.Inverse.TerminalValues.FrameFree

/-! # Frame validity is exactly orthogonality on the listed edges -/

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

theorem Frame.packed (f : Frame I J) (A : Label I J → R) :
    Packed f.edge A ↔ f.Valid A := by
  constructor
  · intro h
    refine ⟨⟨fun _ => h.proj _,fun i k he => h.edge _ _ (Or.inl ⟨i,k,he,rfl,rfl⟩)⟩,
      fun j p => ⟨fun _ => h.proj _,fun a b he =>
        h.edge _ _ (Or.inr (Or.inl ⟨j,p,a,b,he,rfl,rfl⟩))⟩,
      fun j p a i hi => h.edge _ _ (Or.inr (Or.inr (Or.inl ⟨j,p,a,i,hi,rfl,rfl⟩))),
      fun j k hk s t u => h.edge _ _ (Or.inr (Or.inr (Or.inr ⟨j,k,hk,s,t,u,rfl,rfl⟩)))⟩
  · intro h
    constructor
    · rintro (i|⟨j,p,a⟩)
      · exact h.family.proj i
      · have hg := (h.groups j p.val).proj a
        simpa only [view,key,p.property,↓reduceDIte] using hg
    · rintro _ _ (⟨i,k,he,rfl,rfl⟩|⟨j,p,a,b,he,rfl,rfl⟩|⟨j,p,a,i,hi,rfl,rfl⟩|⟨j,k,hk,s,t,u,rfl,rfl⟩)
      · exact h.family.disj i k he
      · exact (h.groups _ _).disj _ _ he
      · exact h.absent _ _ _ _ hi
      · exact h.linked _ _ hk _ _ _

omit [Fintype I] [StarRing R] in
theorem Tree.check_at (a : Tree f) (A : Label I J → R) (i : I) (hi : i ≠ a.base) :
    a.check (axis A) (socket A) i = A (a.neighbor i) := by
  by_cases hk : i∈a.keep
  · simp [check,neighbor,hi,hk,portName,socket]
  · simp [check,neighbor,hk,axis]

end BoundaryDomains.Free
