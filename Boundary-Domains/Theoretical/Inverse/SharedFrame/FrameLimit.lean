import Theoretical.Inverse.SharedFrame.PanelCost
import Theoretical.Inverse.SharedReader.EqualPort

/-! # The same error budget applies to every reader of a frame -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I] [Fintype J] {f : Frame I J} {X : Label I J → R}

theorem Frame.Valid.costs (h : f.Valid X) (D : Scale R) :
    0 ≤ f.loss D X ∧ (1 - ∑ i, D.tr (axis X i)) ≤ f.loss D X ∧
    ∀ j p, (1 - f.points (fun u => D.tr (X u)) j p) ≤ f.loss D X := by
  let L := fun j (p : Extra) => 1 - f.points (fun u => D.tr (X u)) j p.val
  have he j : 0 ≤ ∑ p, L j p := sum_nonneg fun _ _ => h.point_le D _ _
  have hs : 0 ≤ ∑ j, ∑ p, L j p := sum_nonneg fun j _ => he j
  have hb := sub_nonneg.mpr (h.family.cap D univ)
  rw [f.loss_sum]
  refine ⟨add_nonneg hb hs,le_add_of_nonneg_right hs,fun j p => ?_⟩
  by_cases hp : p=.r₁
  · rw [hp,f.first_cost]
    exact le_add_of_nonneg_right hs
  have hm : L j ⟨p,hp⟩ ≤ ∑ p, L j p :=
    single_le_sum (fun _ _ => h.point_le D _ _) (mem_univ _)
  have hn : ∑ p, L j p ≤ ∑ i, ∑ p, L i p := single_le_sum (fun i _ => he i) (mem_univ _)
  exact (hm.trans hn).trans (le_add_of_nonneg_left hb)

theorem Frame.Valid.panels (h : f.Valid X) (he : f.loss D X ≤ δ) (j : J) :
    Panel D δ (f.space X j) (f.view X j) := by
  obtain ⟨hδ,_,hl⟩ := h.costs D
  refine ⟨hδ.trans he,h.corner _,fun p => ⟨h.groups _ _,h.inside _ _,?_⟩,h.linked _⟩
  have hp := (hl j p).trans he
  rw [f.tr_points] at hp
  exact sub_le_iff_le_add'.mp hp

end BoundaryDomains.Free
