import Theoretical.Inverse.Calibration.PathSpan

/-! # Four coordinates for a primary reader and its two reference transports -/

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

theorem four_paths (f : Frame I J) (i j k l : I) (u v w : J)
    (hu : f.src u=i ∧ f.tgt u=j) (hv : f.src v=i ∧ f.tgt v=k)
    (hw : f.src w=j ∧ f.tgt w=l)
    (hji : j ≠ i) (hki : k ≠ i) (hli : l ≠ i) (hkj : k ≠ j)
    (hlj : l ≠ j) (hlk : l ≠ k) :
    ∃ a : Tree f, a.keep={i,j,k,l} ∧ a.base=i ∧
      ∀ (F : I → R) M, f.Maps F M →
        a.atAxis F M j=M u ∧ a.atAxis F M k=M v ∧ a.atAxis F M l=M w*M u := by
  let s : Finset I := {i,j,k,l}
  let p := fun x => if x=l then j else i
  let m := fun x => if x=l then w else if x=k then v else u
  let b := fun x => if x=l then 2 else if x=i then 0 else (1:ℕ)
  have hl x (hx : x∈s) (he : x ≠ i) : x=j ∨ x=k ∨ x=l := by
    simpa [s,he] using hx
  have hh x (hx : x∈s) (he : x ≠ i) : p x ∈ s ∧ b x=b (p x)+1 := by
    rcases hl x hx he with rfl|rfl|rfl <;>
      simp [s,b,p,hji,hki,hlj.symm,hli.symm,hlk.symm]
  have hg x (hx : x∈s) (he : x ≠ i) : f.src (m x)=p x ∧ f.tgt (m x)=x := by
    rcases hl x hx he with rfl|rfl|rfl
    · simpa [m,p,hlj.symm,hkj.symm] using hu
    · simpa [m,p,hlk.symm] using hv
    · simpa [m,p] using hw
  let a : Tree f := ⟨s,i,by simp [s],p,m,fun _ => true,b,hh,fun x hx he => Or.inl (hg x hx he)⟩
  refine ⟨a,rfl,rfl,fun F M hm => ?_⟩
  have ht (x : I) (hx : x∈s) (he : x ≠ i) :
      a.atAxis F M x = M (m x) * a.atAxis F M (p x) := by
    rw [a.step F M hx he]
    change signed (!true) (if f.src (m x)=p x then M (m x) else star (M (m x))) * _ = _
    simp only [(hg x hx he).1,↓reduceIte]
    rfl
  have hroot : a.atAxis F M i=F i := a.at_root F M
  have h₁ := ht j (by simp [s]) hji
  have h₂ := ht k (by simp [s]) hki
  have h₃ := ht l (by simp [s]) hli
  simp only [m,p,hlj.symm,hkj.symm,hlk.symm,↓reduceIte,hroot] at h₁ h₂ h₃
  rw [← hu.1,(hm.move u).src] at h₁
  rw [← hv.1,(hm.move v).src] at h₂
  exact ⟨h₁,h₂,by rwa [h₁] at h₃⟩

end BoundaryDomains.Free
