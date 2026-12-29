import Statement.Inverse.TestGraphs.ColumnData

/-! # The reference port is independent of the order of the pair -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V) (U : V → Forms.Frame m)

variable {Y : Axis → Square m} {w : Core L × Bool}

theorem tuple_feasible : Feasible .complex (tuple U) := by
  exact fun v => ⟨(U v).property,fun _ _ => trivial⟩

theorem reference_sign (v : Ref) (s : Bool) :
    obey L U Y (.inl v,!s) ↔ Y v.val.2 = Reader.flip s (Y v.val.1) := by
  change Y v.val.2 = -(Reader.flip (!s) 1 * Y v.val.1) ↔ _
  cases s <;> simp [Reader.flip]

theorem reference_positive (v : Ref) :
    obey L U Y (.inl v,true) ↔ Y v.val.2 = Y v.val.1 := by
  exact reference_sign L U v false

theorem cross_sign {s : Bool} (he : Y j = Reader.flip s (Y i))
    (hw : w ∈ cross L i j (!s)) : obey L U Y w := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  apply (reference_sign L U v s).mpr
  rw [between] at hv
  split at hv
  · rename_i h
    rw [Finset.mem_singleton] at hv
    subst v
    rw [pairRef]
    split
    · exact he
    · change Y i = Reader.flip s (Y j)
      rw [he]
      cases s <;> simp [Reader.flip]
  · exact (Finset.notMem_empty _ hv).elim

theorem cross_pos (he : Y j = Y i) (hw : w ∈ cross L i j true) :
    obey L U Y w := by
  exact cross_sign L U (Y := Y) (i := i) (j := j) (s := false) he hw

theorem variable_port (v : V) :
    obey L U Y (.inr (.inl v),true) ↔ Y 2 = (U v).val * Y 1 := by
  change Y 2 = -(Reader.flip true (U v).val * Y 1) ↔ _
  simp [Reader.flip]

theorem copy_port (j : J) (x : Use (L j)) :
    obey L U Y (.inr (.inr ⟨j,x⟩),true) ↔
      Y ((L j).copy x).dst = (U ((L j).var x)).val * Y ((L j).copy x).src := by
  change Y ((L j).copy x).dst =
    -(Reader.flip true (U ((L j).var x)).val * Y ((L j).copy x).src) ↔ _
  simp [Reader.flip]

end BoundaryDomains.Compiler
