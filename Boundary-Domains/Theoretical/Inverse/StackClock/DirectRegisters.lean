import Statement.Inverse.StackClock.WindowData
import Theoretical.Inverse.ClockProgram.ClockNames
import Theoretical.Inverse.StackClock.ColumnNorm
import Theoretical.Inverse.StackClock.PackedSequence

/-! # The register tuple and the positive clock on the physical space -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Z' : ℕ → Table V d}

theorem split_layout (W : Split (Square d)) (L : Table V d) (P X Y : Square d)
    (hw : star W.H=W.H) : split (layout W L P X Y)=W := by
  have hf : (fun i => layout W L P X Y (column false i))=W.head := by rfl
  have hg : (fun i => layout W L P X Y (column true i))=W.tail := by rfl
  rw [split,hf,hg,show layout W L P X Y dial=W.H from rfl,hw,half,← two_smul ℂ,smul_smul]
  rw [show ((1/2:ℚ):ℂ)*2=1 by norm_num,one_smul]

theorem split_assembled (p : ℚ) (Z' : ℕ → Table V d) (P X Y : Square (size d n)) :
    split (assembled p Z' n P X Y)=stack p d n :=
  split_layout _ _ _ _ _ (stack_adj _ _ _)

theorem letter_read (p : ℚ) (Z' : ℕ → Table V d) (P X Y : Square (size d n)) (i : V) :
    assembled p Z' n P X Y (letter i)=levels (fun t => Z' t i) n := by rfl

theorem Window.assembled_box (h : Window F M u n s r Z') (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P X Y : Square (size d n)} (g : Receipt F (missing (stack p d n).H
      (levels (fun t => Z' t M.pay) n)) P X Y) :
    ∀ v, InBox F (assembled p Z' n P X Y v) := by
  rintro (i|⟨(_|_),j⟩|(_|_)|(_|_))
  · exact levels_box (f:=fun t => Z' t i) (fun t ht => h.boxes t ht i)
  · exact (stack_columns p F d n j).1
  · exact (stack_columns p F d n j).2
  · exact stack_box F hp hp' d n
  · exact .proj g.proj g.field
  · exact g.first
  · exact g.second

end BoundaryDomains.Controller
