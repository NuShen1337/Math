import Paper.Inverse.RateGraph.StrictGraph

/-! # All endpoint values from strict approximants and an envelope cap -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

theorem graph_endpoints (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ)
    (hx : WindowTransfer G A l B δ) (F : Coeff) :
    strict F A.Adj = ↑(q+l:ℕ) ∧ soft F A.Adj = ↑(q+l:ℕ) := by
  have hv : soft F A.Adj ≤ ↑(q+l:ℕ) := by
    rw [hx.soft_eq,Nat.cast_add]
    refine add_le_add_left ((soft_le_envelope F G.Adj hg.radius).trans
      ((envelope_le hg.radius.le ?_).trans (hg.cap hg.radius.le le_rfl))) _
    intro d hd P hP
    exact (hP.extend (H:=.complex) (fun _ _ => trivial)).le_envelope hd
  have hw : ↑(q+l:ℕ) ≤ strict F A.Adj := by
    by_contra! hs
    let t := min ((↑(q+l:ℕ)-strict F A.Adj)/2) 1
    have ht : 0 < t := lt_min (by linarith) zero_lt_one
    obtain ⟨d,⟨hd,P,hP,he⟩,_⟩ := strict_cover hh hp hg hx F ht (min_le_right _ _)
    have hl : ↑(q+l:ℕ)-t ≤ strict F A.Adj := he.trans (hP.le_envelope hd)
    have h₁ : t ≤ (↑(q+l:ℕ)-strict F A.Adj)/2 := min_le_left _ _
    linarith
  exact ⟨le_antisymm ((strict_le_soft _ _).trans hv) hw,
    le_antisymm hv (hw.trans (strict_le_soft _ _))⟩

end BoundaryDomains.Rates
