import Statement.Inverse.TerminalValues.CopyNames
import Theoretical.Inverse.Dimension.DimensionLaw

/-! # Choosing a largest representative for each name in a finite tracial model -/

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
theorem Scale.copy [Fintype W] (D : Scale R) (g : W → V) (Y : W → R) (i : V) :
    ∃ P, (P=0 ∨ ∃ a, g a=i ∧ Y a=P) ∧ ∀ a, g a=i → D.tr (Y a) ≤ D.tr P := by
  let s : Finset W := univ.filter (fun a => g a=i)
  by_cases he : s.Nonempty
  · obtain ⟨a,ha,ht⟩ := exists_max_image s (fun w => D.tr (Y w)) he
    exact ⟨Y a,Or.inr ⟨a,(mem_filter.mp ha).2,rfl⟩,
      fun b h => ht b (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  · exact ⟨0,Or.inl rfl,fun a h => (he ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim⟩

omit [Fintype I] in
theorem Scale.select [Fintype W] (D : Scale R) (g : W → V) {E : V → V → Prop} {Y : W → R}
    (h : Packed (fun a b => E (g a) (g b)) Y) :
    ∃ U, Packed E U ∧ ∑ a, D.tr (Y a) ≤ ∑ a, D.tr (U (g a)) := by
  choose U hu he using D.copy g Y
  refine ⟨U,⟨?_,?_⟩,sum_le_sum fun a _ => he (g a) a rfl⟩
  · intro i
    rcases hu i with h₀|⟨a,_,ha⟩
    · rw [h₀]
      exact .zero _
    · rw [← ha]
      exact h.proj _
  · intro i j hij
    rcases hu i with h₀|⟨a,ha,h₁⟩
    · rw [h₀,zero_mul]
    rcases hu j with h₀|⟨b,hb,h₂⟩
    · rw [h₀,mul_zero]
    rw [← h₁,← h₂]
    exact h.edge _ _ (by rwa [ha,hb])

end BoundaryDomains.Free
