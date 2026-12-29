import Theoretical.Bounds.Reserve.CrossDistance

/-! # Adding the two simplices, the reserve and the reused edge coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable [Fintype V]

theorem raise_orders (hp : 1 < p) (hh : 0 ≤ h) (ht : 1 / ((p:ℝ)-1) ≤ h)
    (hm : ∀ u v, |M u v| ≤ 1) (hd : deltaOK G δ) (hr : ∀ u, (soft G u).card ≤ r)
    (hb : budget G δ ε h p) (c : V → Fin χ) (hc : ∀ u v, v ∈ G.adj u → c u ≠ c v)
    (hg : d ∈ innerOrders G M δ) :
    d + 2*p*χ + 2*(Δ+1)*r ∈ distances G M ε p h := by
  obtain ⟨g,hg⟩ := hg
  obtain ⟨A,ha⟩ := simplex_exists hp
  obtain ⟨z,hz,hz'⟩ := corrections hd hh hr hb
  obtain ⟨T⟩ := fresh_coordinates d χ (2*(Δ+1)*r) hp.le
  refine ⟨fun v i => T (raised g z c A h v i),?_,?_⟩
  · intro v i j
    rw [move_points,raised_within hh hp (reserve_small hp ht).2 ha hg.1 hz]
  · intro u v hv i j
    rw [move_points]
    exact raised_test hh (reserve_small hp ht).2 ha hg hz hv (hc u v hv) (hm u v)
      (hb.1 u v hv) (hz' u v hv) i j

end BoundaryDomains.Bounds.Bridge
