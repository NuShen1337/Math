import Theoretical.Bounds.ReadMetric.EdgeTest

/-! # Decoding a feasible length table without adjoining coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem read_gram {Y : V → Label p → Space m}
    (hp : 1 < p) (hh : 0 < h) (hh' : h ≤ 1/2) (hm : ∀ u v, |M u v| ≤ 1)
    (he : deltaOK G ε) (he' : ∀ u v, v ∈ G.adj u → ε u v ≤ 1)
    (hf : fits G M ε h Y) :
    Gram (fun u v => v ∈ G.adj u) M (readError h ε) (fun u => decoded h (Y u)) := by
  refine ⟨fun u => decoded_norm hp hh (hf.1 u),?_⟩
  intro u v hv
  apply mean_decode hh
  intro i j
  have ht := (between_range hh.le (hm u v) i j).2
  exact mean_bound (by omega) i j (he u v hv).1 (he' u v hv) (by linarith)
    (fun a b => hf.2 u v hv (i,a) (j,b))

theorem read_orders (hp : 1 < p) (hh : 0 < h) (hh' : h ≤ 1/2)
    (hm : ∀ u v, |M u v| ≤ 1)
    (he : deltaOK G ε) (he' : ∀ u v, v ∈ G.adj u → ε u v ≤ 1) :
    distances G M ε p h ⊆ innerOrders G M (readError h ε) := by
  rintro m ⟨Y,hY⟩
  exact ⟨_,read_gram hp hh hh' hm he he' hY⟩

end BoundaryDomains.Bounds.Bridge
