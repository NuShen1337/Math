import Paper.Inverse.RateGraph.StrictGraph
import Theoretical.Inverse.RateLaw.TerminalBarriers
import Paper.Inverse.Assembly.Tolerance

/-! # Strict nonattainment and the exact inverse-slack order at zero -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

theorem graph_missing (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ)
    (hx : WindowTransfer G A l B δ) (F : Coeff) (d : ℕ) :
    ¬ Reaches F A.Adj 0 (↑(q+l:ℕ)) d := by
  rw [Nat.cast_add]
  intro hd
  have he := hx.read le_rfl hx.radius.le hd
  rw [mul_zero] at he
  obtain ⟨hd,P,hP,hv⟩ := he
  obtain ⟨i,hi,_,he'⟩ := hg.read le_rfl hg.radius.le
    ⟨hd,P,hP.extend (fun _ _ => trivial),hv⟩
  rw [mul_zero] at he'
  exact (positive_price u .complex hh hp hi).ne' he'

theorem strict_cost (hh : 0 < h) (hp : 0 < p) (hg : Compiled (list u h p) G q K ρ)
    (hx : WindowTransfer G A l B δ) (F : Coeff) (ht : 0 < t) (he : t ≤ 1) :
    ∃ d : ℕ, Minimum F A.Adj 0 (↑(q+l:ℕ)-t) d ∧
      1/t ≤ (d:ℝ) ∧ (d:ℝ) ≤ 704*radix h/t := by
  obtain ⟨i,hi,hv⟩ := strict_cover hh hp hg hx F ht he
  obtain ⟨d,hd,hm⟩ := hi.exists_minimum
  refine ⟨d,hm,?_,(Nat.cast_le.mpr hd).trans hv⟩
  rw [div_le_iff₀ ht]
  by_contra! hv'
  exact graph_missing hh hp hg hx F d ((grid_reaches ht.le hv').mp hm.hit)

end BoundaryDomains.Rates
