import Theoretical.Inverse.Balance.EqualAxes
import Paper.Inverse.Repair.AxisRanks

/-! # Equalizing all eleven dimensions before choosing the row or the error estimate -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) (11*m)} {Q : Choices R K (11*m)}

theorem Repairs.equalize (h : Repairs D P z Q) (hp : Fits F D.edge z P) :
    ∃ Z : K → Axes (11*m) m, (∀ k, Orthogonal (Z k)) ∧
      ∀ (a : Allowance) (k : K), StarCost D P z a k → Permits a 25670 → ∀ i,
        Near a 102680 (spaces (Z k) i) (Q.base k i) ∧
        Near a 102701 (spaces (Z k) i) (P (rail k i)) := by
  choose Z hz he using fun k => balanced_axes (h.base k).clique
  refine ⟨Z,hz,fun a k hc ht i => ?_⟩
  have hv := he k a i (h.star_rank hp hc ht i)
  obtain ⟨r,hk,-,hr⟩ := hc 0
  have hu := hr.base
  rw [hk] at hu
  exact ⟨hv,hv.trans (h.frame_near _ hu i)⟩

end BoundaryDomains.Compiler
