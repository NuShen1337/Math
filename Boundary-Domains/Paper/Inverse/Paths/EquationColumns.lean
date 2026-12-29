import Theoretical.Inverse.Paths.Products
import Theoretical.Inverse.Axes.Retained

/-! # The two columns and the exact number of retained directions -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (p : Row V) {X : Table V m}

theorem Row.columns (h : Orthogonal Z) (hx : Feasible F X) :
    (p.trailCol Z X)ᴴ * p.trailCol Z X = 1 ∧ (p.signCol Z)ᴴ * p.signCol Z = 1 ∧
    (p.signCol Z)ᴴ * p.trailCol Z X =
      ((Real.sqrt p.terms:ℂ)⁻¹ * (Real.sqrt (1 + Fintype.card (Step p) : ℕ):ℂ)⁻¹) • p.value X := by
  refine ⟨p.trail_iso h hx,p.sign_iso h,?_⟩
  rw [p.inner X h,p.count_ends,p.count_path]

theorem Row.data_vertex (h : Orthogonal Z) (hx : Feasible F X) (hz : 0 ≤ z) :
    ∃ P : Square d, IsProjection P ∧ plane (p.trailCol Z X) * P = P ∧
      ‖plane (p.signCol Z) * P‖ ≤ z ∧ P.rank + badCount (p.value X) z = m := by
  exact final_vertex (p.trail_iso h hx) (p.sign_iso h) (p.inner X h) p.scale_bound hz

theorem Row.data_strict (h : Orthogonal Z) (hx : Feasible F X) :
    ∃ P : Square d, IsProjection P ∧ plane (p.trailCol Z X) * P = P ∧
      plane (p.signCol Z) * P = 0 ∧ P.rank + (p.value X).rank = m := by
  obtain ⟨P,hp,he,ht,hr⟩ := p.data_vertex h hx le_rfl
  rw [badCount_at_zero] at hr
  exact ⟨P,hp,he,norm_le_zero_iff.mp ht,hr⟩

end BoundaryDomains.Compiler
