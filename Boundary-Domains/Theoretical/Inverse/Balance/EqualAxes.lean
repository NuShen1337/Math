import Theoretical.Inverse.Balance.Coordinates
import Theoretical.Inverse.Balance.FillAxes
import Theoretical.Inverse.LocalEstimates.Comparisons

/-! # One balanced frame for all local error bounds -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

theorem double_charge (a : Allowance) : 2*a.charge 25670 ≤ a.charge 51340 := by
  have hv := a.valid
  cases he : a.method <;> simp only [Allowance.charge,he] <;> norm_num <;> linarith

theorem balanced_axes {T : Table Axis (11*m)} (h : Clique T) :
    ∃ Z : Axes (11*m) m, Orthogonal Z ∧ ∀ (a : Allowance) (i : Axis),
      |((T i).rank:ℝ)-m| ≤ 2*a.charge 25670 → Near a 102680 (spaces Z i) (T i) := by
  obtain ⟨A,ha,ht,hr⟩ := trim_axes h m
  obtain ⟨S,hs,hsa,hsr⟩ := fill_axes ha (fun i => (hr i).le.trans (min_le_left _ _))
  obtain ⟨Z,hz,he⟩ := coordinates_of_frame hs hsr
  refine ⟨Z,hz,fun a i hi => ?_⟩
  rw [he]
  have hd := abs_le.mp (hi.trans (double_charge a))
  have hg : 0 ≤ a.charge 51340 := (abs_nonneg _).trans (hi.trans (double_charge a))
  have hh : ((A i).rank:ℝ) = min (m:ℝ) (T i).rank := by rw [hr,Nat.cast_min]
  have h₁ : Near a 51340 (S i) (A i) := by
    apply Near.nested (hs.proj i) (ha.proj i) (hsa i)
    rw [hsr,hh,← min_add_add_right]
    apply le_min <;> linarith
  have h₂ : Near a 51340 (T i) (A i) := by
    apply Near.nested (h.proj i) (ha.proj i) (ht i)
    rw [hh,← min_add_add_right]
    apply le_min <;> linarith
  exact h₁.trans h₂.rev

end BoundaryDomains.Compiler
