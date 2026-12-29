import Statement.Inverse.TestGraphs.SystemData
import Theoretical.Inverse.Axes.AxisScale
import Theoretical.Inverse.Axes.AxisTest

/-! # Coordinate equalities give the required test edges -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type} {S : Tests R K} {U : R → Forms.Frame m}

theorem support_edge (h : Orthogonal Z) (Y : Axis → Square m) (i : Axis)
    (hi : Y i = 0) (k : ℕ) : spaces Z i * normalized k (stack Z Y) = 0 := by
  rw [normalized,Matrix.mul_smul,(coords_zero h i _).mpr ((h.coord_stack Y i).trans hi),smul_zero]

theorem signed_edge (h : Orthogonal Z) (S : Tests R K) (U : R → Forms.Frame m)
    (Y : Axis → Square m) (r : R) (s : Bool)
    (he : Y (S.pair r).dst = -(Reader.flip s (U r).val * Y (S.pair r).src))
    (k : ℕ) : onAxes S U Z r s * normalized k (stack Z Y) = 0 := by
  have ht : onAxes S U Z r s * stack Z Y = 0 := by
    rw [onAxes,coords_signed h (S.pair r).distinct,h.coord_stack,h.coord_stack]
    exact he
  rw [normalized,Matrix.mul_smul,ht,smul_zero]

theorem contact_frame (h : Orthogonal Z) (S : Tests R K) (U : R → Forms.Frame m)
    (u : K) (Y : Axis → Square m) (hn : (S.support u).Nonempty)
    (hu : ∀ i ∈ S.support u, Y i ∈ unitary (Square m))
    (hz : ∀ i ∉ S.support u, Y i = 0)
    (he : ∀ w ∈ S.ports u, Y (S.pair w.1).dst =
      -(Reader.flip w.2 (U w.1).val * Y (S.pair w.1).src)) :
    let B := normalized (S.support u).card (stack Z Y)
    Bᴴ * B = 1 ∧ (∀ i ∉ S.support u, spaces Z i * B = 0) ∧
      ∀ w ∈ S.ports u, onAxes S U Z w.1 w.2 * B = 0 := by
  exact ⟨normalized_stack h _ hn _ hu hz,fun i hi => support_edge h Y i (hz i hi) _,
    fun w hw => signed_edge h S U Y w.1 w.2 (he w hw) _⟩

end BoundaryDomains.Compiler
