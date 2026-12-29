import Statement.Bounds.Anchors.CodeData
import Theoretical.Bounds.Labels.AnchorPlane
import Theoretical.Bounds.Labels.LabelOverlap
import Theoretical.Bounds.Labels.AnchorBounds
import Theoretical.Bounds.Labels.CenteredSum

/-! # Constructing the simplex and the labels in one B-dimensional space -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem flat_labels (c : V → Fin χ) (g : V → Word L)
    (hu : 0 < u) (hB : 0 < B) (hL : 0 < L) (hn : Fintype.card (Coord χ L) = B+1)
    (hh : 2 < (L:ℝ)*u^2)
    (hg : ∀ v w, v ≠ w → |correlation (g v) (g w)| < (L:ℝ)*u) :
    ∃ (a : Fin (B+1) → Space B) (t : V → Bool → Space B), Labels c u a t := by
  obtain ⟨f,hf,hs⟩ := simplex_coordinates hn
  let e := (Fintype.equivFinOfCardEq hn).symm
  let a := fun j => f (vertex B (e j))
  let t := fun v i => f (tag (c v,i) (g v))
  have hu' (x : Row (Coord χ L)) (hx : x ∈ plane (Coord χ L)) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,hf x hx x hx,real_inner_self_eq_norm_sq]
  obtain ⟨hz,hsep⟩ := separated_tags c hu hL g hg
  refine ⟨a,t,hB,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Equiv.sum_comp e (fun i => f (vertex B i))).trans
      (hs _ (vertex_plane B) (sum_vertex _ _))
  · intro j
    exact (hu' _ (vertex_plane B (e j))).trans (vertex_unit hB hn _)
  · intro i j hij
    unfold a
    rw [hf _ (vertex_plane B _) _ (vertex_plane B _),vertex_gram hB hn]
    simp [hij]
  · exact fun v i => (hu' _ (tag_plane (c v,i) (g v))).trans (tag_norm hL _ _)
  · intro v w i j he
    unfold t
    rw [hf _ (tag_plane _ _) _ (tag_plane _ _)]
    exact hz v w i j he
  · intro v w i j he
    unfold t
    rw [hf _ (tag_plane _ _) _ (tag_plane _ _)]
    exact hsep v w i j he
  intro j v i
  unfold a t
  rw [hf _ (vertex_plane B _) _ (tag_plane _ _)]
  exact vertex_tag hB hn hL hu hh _ _ _

end BoundaryDomains.Bounds.Anchor
