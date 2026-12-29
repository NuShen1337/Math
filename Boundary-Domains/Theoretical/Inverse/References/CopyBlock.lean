import Theoretical.Inverse.References.CopySigns

/-! # All four coordinates are read from the same root block -/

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

/-- The fourth coordinate uses one reference edge and one primary edge.
Keeping their sum here gives the rank allowance of Volume I, Section 23. -/
theorem Accurate.copy_column (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (x : Use (L j)) (i : Axis) :
    Near a (2^31 + 2605446) (Y.block (.inr (.inl ⟨j,x⟩)) i)
      (script L Y.var (.inr (.inl ⟨j,x⟩)) i * Y.block (.inr (.inl ⟨j,x⟩)) 1) := by
  rw [script]
  by_cases hi : i ∈ (L j).copySupport x
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := four_values Y.var (L j) x
    simp only [Row.copySupport,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rw [h₁,Matrix.one_mul]
      exact Near.refl _ _ _
    · rw [h₂]
      exact (h.primary_edge hp hc x).weak (by decide)
    · rw [h₃,Matrix.one_mul]
      exact (h.source_edge hp hc hs x).weak (by decide)
    · rw [h₄]
      exact ((h.target_edge hp hc hs x).trans (h.primary_edge hp hc x)).weak (by decide)
  · rw [four,ite_eq_right hi,Matrix.zero_mul]
    exact (h.excluded hp hc (active_copy_test L j x) hi).weak (by decide)

theorem Accurate.copy_map (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (x : Use (L j)) :
    Near a (3*2^37) (Y.maps (.inr (.inr ⟨j,x⟩))).val (Y.var ((L j).var x)).val := by
  obtain ⟨_,_,hi,ht⟩ := four_values Y.var (L j) x
  have he := Y.compare (.inr (.inl ⟨j,x⟩)) (Y.maps (.inr (.inr ⟨j,x⟩)))
    (Y.var ((L j).var x)) (Y.bounded _ 1) (h.copy_column hp hc hs x)
    (i := ((L j).copy x).src) (t := ((L j).copy x).dst) hi ht (h.copy_edge hp hc x)
  exact he.weak (by decide)

end BoundaryDomains.Compiler
