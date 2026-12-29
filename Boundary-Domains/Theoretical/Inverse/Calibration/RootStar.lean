import Theoretical.Inverse.Calibration.PathSpan

/-! # Radial tests include all signed columns -/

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

theorem radial (f : Frame I J) (s : Finset I) {i : I} (hi : i∈s) (w : I → J)
    (e : I → Bool) (hr : ∀ k∈s, k ≠ i → f.src (w k)=i ∧ f.tgt (w k)=k) :
    ∃ a : Tree f, a.keep=s ∧ a.base=i ∧ a.via=w ∧ a.bit=e ∧
      ∀ (F : I → R) M, f.Maps F M → ∀ k∈s, k ≠ i →
        a.atAxis F M k = signed (!(e k)) (M (w k)) := by
  let a : Tree f := ⟨s,i,hi,fun _ => i,w,e,fun k => if k=i then 0 else 1,
    fun k _ hk => ⟨hi,by simp [hk]⟩,fun k hm hk => Or.inl (hr k hm hk)⟩
  refine ⟨a,rfl,rfl,rfl,rfl,?_⟩
  intro F M h k hm hk
  rw [a.step F M hm hk]
  have hl := (h.move (w k)).signed (!(e k))
  rw [(hr k hm hk).1] at hl
  have he : a.move M k = signed (!(e k)) (M (w k)) := by
    change signed (!(e k)) (if f.src (w k)=i then M (w k) else star (M (w k)))=_
    simp only [(hr k hm hk).1,↓reduceIte]
  rw [he,show a.parent k=a.base from rfl,a.at_root]
  exact hl.src

end BoundaryDomains.Free
