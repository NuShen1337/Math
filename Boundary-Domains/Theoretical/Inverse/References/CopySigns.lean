import Theoretical.Inverse.References.Crossings

/-! # The two directed edges and two reference edges of a copy test -/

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

theorem active_copy_test (L : J → Row V) (j : J) (x : Use (L j)) :
    activeTest L j (.inr (.inl ⟨j,x⟩)) := by
  exact ⟨.inr (.inl x),rfl⟩

theorem active_copy_map (L : J → Row V) (j : J) (x : Use (L j)) :
    activeReader L j (.inr (.inr ⟨j,x⟩)) := by
  exact ⟨.inr (.inr x),rfl⟩

theorem active_variable (L : J → Row V) (j : J) (x : Use (L j)) :
    activeReader L j (.inr (.inl ((L j).var x))) := by
  have hv : (L j).var x ∈ (L j).variables := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  exact ⟨.inr (.inl ⟨_,hv⟩),rfl⟩

theorem Accurate.primary_edge (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (x : Use (L j)) :
    Near a 2605446 (Y.block (.inr (.inl ⟨j,x⟩)) 2)
      ((Y.var ((L j).var x)).val * Y.block (.inr (.inl ⟨j,x⟩)) 1) := by
  have hv := h.forward hp hc (active_copy_test L j x) (active_variable L j x)
    (by
      rw [contactsAt,copyPorts]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
  simpa only [readerPair,primary,Decoded.var] using hv

theorem Accurate.copy_edge (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (x : Use (L j)) :
    Near a 2605446 (Y.block (.inr (.inl ⟨j,x⟩)) ((L j).copy x).dst)
      ((Y.maps (.inr (.inr ⟨j,x⟩))).val * Y.block (.inr (.inl ⟨j,x⟩)) ((L j).copy x).src) := by
  have hv := h.forward hp hc (active_copy_test L j x) (active_copy_map L j x)
    (by
      rw [contactsAt,copyPorts]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  simpa only [readerPair] using hv

theorem Accurate.source_edge (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (x : Use (L j)) :
    Near a (2^31) (Y.block (.inr (.inl ⟨j,x⟩)) ((L j).copy x).src)
      (Y.block (.inr (.inl ⟨j,x⟩)) 1) := by
  apply h.cross_forward hp hc hs (active_copy_test L j x)
  intro w hw
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hw)

theorem Accurate.target_edge (h : Accurate P a j Y)
    (hp : Fits F (setup L).control z P) (hc : ChargedRow L P z a j) (hs : Calibrated Y)
    (x : Use (L j)) :
    Near a (2^31) (Y.block (.inr (.inl ⟨j,x⟩)) ((L j).copy x).dst)
      (Y.block (.inr (.inl ⟨j,x⟩)) 2) := by
  apply h.cross_forward hp hc hs (active_copy_test L j x)
  intro w hw
  exact Finset.mem_union_right _ hw

end BoundaryDomains.Compiler
