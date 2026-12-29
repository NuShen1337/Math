import Theoretical.Inverse.Calibration.BlockCost
import Theoretical.Inverse.TestGraphs.ColumnGram
import Theoretical.Inverse.Calibration.RootLength

/-! # The two transported root coordinates in a reference triangle -/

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

variable {P : Table (Node L) (11*m)}

theorem active_ref (L : J → Row V) (j : J) (v : Ref) : activeReader L j (.inl v) := by
  exact ⟨.inl v,rfl⟩

theorem active_triangle (L : J → Row V) (j : J) (t : Triangle) :
    activeTest L j (.inl t) := by
  exact ⟨.inl t,rfl⟩

theorem Accurate.triangle_edge (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j)
    (t : Triangle) (v : Ref) (hv : v ∈ t.refs) :
    Near a 2605446 (Y.block (.inl t) v.val.2)
      ((Y.maps (.inl v)).val * Y.block (.inl t) v.val.1) := by
  apply h.forward hp hc (active_triangle L j t) (active_ref L j v)
  exact Finset.mem_image.mpr ⟨v,hv,rfl⟩

theorem Accurate.triangle_root (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (t : Triangle) (i : Axis) (hi : i ∈ t.support) :
    Near a 2605446 (Y.block (.inl t) i) (Y.block (.inl t) 0) := by
  simp only [Triangle.support,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact Near.refl _ _ _
  · have he := h.triangle_edge hp hc t t.rootA (by simp [Triangle.refs])
    rw [hs _ rfl,Matrix.one_mul] at he
    exact he
  · have he := h.triangle_edge hp hc t t.rootB (by simp [Triangle.refs])
    rw [hs _ rfl,Matrix.one_mul] at he
    exact he

end BoundaryDomains.Compiler
