import Statement.Inverse.Calibration.RotationData
import Theoretical.Inverse.Axes.AxisStack
import Theoretical.Foundations.HermitianForms.Overlaps

/-! # Gauge invariance of every output projection -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

open Forms

theorem Orthogonal.rebase (h : Orthogonal Z) (D : Axis → Frame m) :
    Orthogonal (fun i => Z i * (D i).val) := by
  constructor
  intro i j
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Z i)ᴴ,h.gram]
  split
  · subst j
    rw [Matrix.one_mul,frame_cancel]
  · rw [Matrix.zero_mul,Matrix.mul_zero]

theorem plane_rebase (A : Block ℂ d m) (D : Frame m) : plane (A * D.val) = plane A := by
  rw [plane,plane,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A D.val,
    frame_back,Matrix.mul_one]

theorem spaces_rebase (Z : Axes d m) (D : Axis → Frame m) (i : Axis) :
    spaces (fun k => Z k * (D k).val) i = spaces Z i := by
  exact plane_rebase _ _

theorem axis_rebase (Z : Axes d m) (D : Axis → Frame m) (U : Frame m) (i j : Axis) :
    axisMap (fun k => Z k * (D k).val) i j (star (D j) * U * D i).val =
      axisMap Z i j U.val := by
  change Z j * (D j).val * ((D j).valᴴ * U.val * (D i).val) * (Z i * (D i).val)ᴴ = _
  simp only [axisMap,conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D j).val,frame_back,Matrix.one_mul,
    ← Matrix.mul_assoc (D i).val,frame_back,Matrix.one_mul]

theorem graph_rebase (Y : Decoded L m) (D : Axis → Frame m) (v : Core L) (s : Bool) :
    onAxes (setup L) (Y.rotate D) (fun k => Y.axes k * (D k).val) v s =
      onAxes (setup L) Y.maps Y.axes v s := by
  simp only [onAxes,setup,axisGraph,spaces_rebase,Decoded.rotate,axis_rebase]

theorem Decoded.root_identity (Y : Decoded L m) (v : Ref) (h : v.val.1 = 0) :
    (Y.rotate Y.reference (.inl v)).val = 1 := by
  rcases v with ⟨⟨i,j⟩,hj⟩
  change i = 0 at h
  subst i
  change 0 < j at hj
  change (Y.reference j).valᴴ * (Y.maps (.inl ⟨(0,j),hj⟩)).val * (Y.reference 0).val = 1
  simp only [Decoded.reference,dite_eq_left hj,dite_eq_right (lt_irrefl (0:Axis)),frame_cancel,Matrix.one_mul]
  rfl

end BoundaryDomains.Compiler
