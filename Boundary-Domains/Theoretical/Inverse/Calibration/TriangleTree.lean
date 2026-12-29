import Theoretical.Inverse.Calibration.RootStar

/-! # The triangle identifies the reference between two nonroot axes -/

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

theorem triangle (f : Frame I J) (u v j : J) (h : f.src u=f.root) (k : f.src v=f.root)
    (hs : f.tgt u=f.src j) (ht : f.tgt v=f.tgt j) :
    ∃ a : Tree f, a.keep={f.root,f.src j,f.tgt j} ∧ a.base=f.root ∧
      ∀ (F : I → R) M, f.Maps F M → a.joinMap F M j = M v * star (M u) := by
  have h₁ : f.src j ≠ f.root := by
    rw [← hs,← h]
    exact (f.slots u).injective.ne (by decide)
  have h₂ : f.tgt j ≠ f.root := by
    rw [← ht,← k]
    exact (f.slots v).injective.ne (by decide)
  have h₃ : f.tgt j ≠ f.src j := (f.slots j).injective.ne (by decide)
  let w := fun i => if i=f.src j then u else v
  let s : Finset I := {f.root,f.src j,f.tgt j}
  have hw i (hi : i∈s) (he : i ≠ f.root) : f.src (w i)=f.root ∧ f.tgt (w i)=i := by
    simp only [s,mem_insert,mem_singleton,he,false_or] at hi
    rcases hi with rfl|rfl
    · simpa [w] using And.intro h hs
    · simpa [w,h₃] using And.intro k ht
  obtain ⟨a,ha,hb,_,_,he⟩ := radial f s (i:=f.root) (by simp [s]) w (fun _ => true) hw (R:=R)
  refine ⟨a,ha,hb,fun F M hm => ?_⟩
  rw [Tree.joinMap,he F M hm _ (by simp [s]) h₂,he F M hm _ (by simp [s]) h₁]
  simp [signed,w,h₃]

end BoundaryDomains.Free
