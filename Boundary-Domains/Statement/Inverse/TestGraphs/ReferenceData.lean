import Statement.Inverse.Paths.ScriptData
import Statement.Inverse.Compiler.LayoutData

/-! # References indexed by unordered pairs and directed copies of letters -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

abbrev Ref := {p : Axis × Axis // p.1 < p.2}

abbrev Triangle := {v : Ref // v.val.1 ≠ 0}

def ordered (v : Ref) : AxisPair := ⟨v.val.1,v.val.2,v.property.ne⟩

def pairRef (i j : Axis) (h : i ≠ j) : Ref :=
  if he : i < j then ⟨(i,j),he⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt he) h.symm⟩

def Triangle.first (u : Triangle) := u.val.val.1

def Triangle.second (u : Triangle) := u.val.val.2

def Triangle.rootA (u : Triangle) : Ref := ⟨(0,u.first),Fin.pos_of_ne_zero u.property⟩

def Triangle.rootB (u : Triangle) : Ref :=
  ⟨(0,u.second),lt_trans (Fin.pos_of_ne_zero u.property) u.val.property⟩

def Triangle.refs (u : Triangle) : Finset Ref := {u.rootA,u.rootB,u.val}

def Triangle.support (u : Triangle) : Finset Axis := {0,u.first,u.second}

def primary : AxisPair := ⟨1,2,by decide⟩

def AxisPair.opposite (p : AxisPair) : AxisPair := ⟨p.dst,p.src,p.distinct.symm⟩

def Row.way (p : Row V) (x : Step p) : AxisPair :=
  ⟨p.before x,p.axis x,by
    intro he
    have hx : p.prev x = some x := by
      have hn (t : Step p) : p.axis t ≠ 0 := by
        intro h
        have hh : (p.axis t).val = 0 := congrArg Fin.val h
        have : 3 + (p.number t).val = 0 := hh
        omega
      unfold before at he
      cases h : p.prev x with
      | none =>
        rw [h] at he
        exact (hn _ he.symm).elim
      | some y =>
        rw [h] at he
        have hy : p.number y = p.number x :=
          Fin.ext (Nat.add_left_cancel (show 3 + (p.number y).val = 3 + (p.number x).val
            from congrArg Fin.val he))
        exact congrArg some ((orderedIndex (Step p)).injective
          (Fin.ext (congrArg (@Fin.val 8) hy)))
    rw [prev] at hx
    split at hx
    · exact Nat.succ_ne_self _ (congrArg (fun t : Step p => t.2.val) (Option.some.inj hx))
    · contradiction⟩

def Row.directed (p : Row V) (x : Step p) : AxisPair :=
  if reverse (p.letter x) then (p.way x).opposite else p.way x

end BoundaryDomains.Compiler
