import Theoretical.Inverse.References.Stars
import Theoretical.Inverse.References.CancelRoot

/-! # Forcing all 55 reference maps with the 45 triangles -/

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

theorem Accurate.triangle_column (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (t : Triangle) (i : Axis) :
    Near a 2605446 (Y.block (.inl t) i)
      (script L Y.var (.inl t) i * Y.block (.inl t) 0) := by
  rw [script,three]
  split
  · rw [Matrix.one_mul]
    exact h.triangle_root hp hc hs t i (by assumption)
  · rw [Matrix.zero_mul]
    exact (h.excluded hp hc (active_triangle L j t) (show i ∉ t.support from by assumption)).weak
      (by decide)

theorem Accurate.all_references (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (v : Ref) : Near a (2^30) (Y.maps (.inl v)).val 1 := by
  by_cases h₀ : v.val.1 = 0
  · rw [hs v h₀]
    exact Near.refl _ _ _
  let t : Triangle := ⟨v,h₀⟩
  have hi : script L Y.var (.inl t) v.val.1 = 1 := by
    rw [script,three,ite_eq_left (show v.val.1 ∈ t.support by
      simp [Triangle.support,Triangle.first,t])]
  have hj : script L Y.var (.inl t) v.val.2 = (1 : Frame m).val := by
    rw [script,three,ite_eq_left (show v.val.2 ∈ t.support by
      simp [Triangle.support,Triangle.second,t])]
    rfl
  have he := h.triangle_edge hp hc t v (by simp [Triangle.refs,t])
  have hu := Y.compare (.inl t) (Y.maps (.inl v)) 1 (Y.bounded _ 0)
    (h.triangle_column hp hc hs t) hi hj he
  exact hu.weak (by decide)

end BoundaryDomains.Compiler
