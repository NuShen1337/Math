import Theoretical.Foundations.FullWindow.AllowedVacancy

/-! # Counting surviving answers at one or two distinct questions -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem Arena.row_subset (G : Arena m n) (x : Fin m) :
    (G.allowed x).image (fun a => (x,a)) ⊆ G.vertices := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  exact (G.vertex_iff _).mpr ha

theorem Arena.row_size (G : Arena m n) (x : Fin m) :
    (G.allowed x).card ≤ G.vertices.card := by
  have hh := card_le_card (G.row_subset x)
  rwa [card_image_of_injective _ (fun _ _ h => Prod.mk.inj h |>.2)] at hh

theorem Arena.two_sizes (G : Arena m n) (hxy : x ≠ y) :
    (G.allowed x).card + (G.allowed y).card ≤ G.vertices.card := by
  have h : Disjoint ((G.allowed x).image (fun a => (x,a)))
      ((G.allowed y).image (fun a => (y,a))) := by
    apply Finset.disjoint_left.mpr
    intro v hu hv
    obtain ⟨_,_,rfl⟩ := mem_image.mp hu
    obtain ⟨_,_,he⟩ := mem_image.mp hv
    exact hxy (Prod.mk.inj he).1.symm
  have hh := card_le_card (union_subset (G.row_subset x) (G.row_subset y))
  rwa [card_union_of_disjoint h,card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),
    card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)] at hh

theorem Arena.window_cap {U : Table G.vertices d} (h : Fits F G.trimmed.Adj z U)
    (hd : 0 < d) (hz : 0 ≤ z) (hs : (G.vertices.card:ℝ)*z < 1)
    (hn : ∀ x, (G.allowed x).Nonempty) : score U ≤ (m:ℝ) := by
  have hr := G.row_size ⟨0,G.questions⟩
  have hb := lt_of_lt_of_le (card_pos.mpr (hn _)) hr
  obtain ⟨hp,he⟩ := Arena.vacancy_formula h hd hz G.row_size (by linarith) hb
  exact sub_nonneg.mp (he ▸ sum_nonneg fun i _ => hp i)

end BoundaryDomains.Saturation
