import Statement.Bounds.Bridge.ReserveData

/-! # An explicit coordinate set for the two simplices and the two reserve axes -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

abbrev Axes (d p χ q : ℕ) :=
  Fin d ⊕ Fin q ⊕ Fin χ ⊕ Fin χ ⊕ (Fin χ × Bool) × Fin (p-1)

def combine (x : Space d) (z : Space q) (b c : ℝ) (k : Fin χ) (i : Bool)
    (a : Space (p-1)) : EuclideanSpace ℝ (Axes d p χ q) :=
  WithLp.toLp 2 (Sum.elim x (Sum.elim z (Sum.elim (fun j => if j = k then b else 0)
    (Sum.elim (fun j => if j = k then c else 0)
      (fun t => if t.1 = (k,i) then a t.2 else 0)))))

def raised (g : V → Space d) (z : V → Space q) (c : V → Fin χ)
    (A : Fin p → Space (p-1)) (h : ℝ) (v : V) (i : Label p) :
    EuclideanSpace ℝ (Axes d p χ q) :=
  combine (p := p) ((sign i.1 * Real.sqrt h / 2) • g v) (z v)
    (Real.sqrt (reserve p / 2)) (Real.sqrt (reserve p / 2 - ‖z v‖^2))
    (c v) i.1 (Real.sqrt (1/2 - reserve p) • A i.2)

def simplexForm (A : Fin p → Space (p-1)) : Prop :=
  ∀ i j, ⟪A i,A j⟫_ℝ = if i = j then 1 else -1 / ((p:ℝ)-1)

def neighbors (G : Test V s Δ) (p : ℕ) (u : V × Label p) : Finset (V × Label p) :=
  ((insert u.1 (G.adj u.1)) ×ˢ univ).erase u

end BoundaryDomains.Bounds.Bridge
