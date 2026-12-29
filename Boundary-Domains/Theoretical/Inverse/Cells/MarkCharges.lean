import Statement.Inverse.Repair.FrameData
import Theoretical.Inverse.LocalEstimates.SquareErrors

/-! # Which occurrences pay for a shared reference or a private arm -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem row_charge (g : Method) (P : Table (Node L) d) (hz : 0 ≤ z) (j : J) :
    ChargedRow L P z (localAllowance g d z hz (missing L P j)) j := by
  intro b
  apply (local_covers g d hz (missing L P j)).reduce
  exact Finset.single_le_sum (f := fun b => markLost (setup L).layout P (markAt L j b))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem ChargedRow.frame (h : ChargedRow L P z a j) :
    Charged (setup L).layout P z a (.inl none) := by
  exact h (.inl none)

theorem ChargedRow.reader (h : ChargedRow L P z a j) {r : Core L} (hr : activeReader L j r) :
    ReaderCost (setup L).layout P z a (.inl r) := by
  obtain ⟨x,rfl⟩ := hr
  exact ⟨h.frame,fun q => h (.inr (.inl x,q))⟩

theorem ChargedRow.main_star (h : ChargedRow L P z a j) :
    StarCost (setup L).layout P z a none := by
  intro i
  let v : Ref := ⟨(0,i.succ),Fin.succ_pos _⟩
  exact ⟨.inl (.inl v),rfl,rfl,h.reader ⟨.inl v,rfl⟩⟩

theorem ChargedRow.private_base (h : ChargedRow L P z a j) {u : Trial L} (hu : activeTest L j u) :
    Charged (setup L).layout P z a (.inl (some u)) := by
  obtain ⟨x,rfl⟩ := hu
  exact h (.inl (some x))

theorem ChargedRow.private_star (h : ChargedRow L P z a j) {u : Trial L} (hu : activeTest L j u) :
    StarCost (setup L).layout P z a (some u) := by
  obtain ⟨x,rfl⟩ := hu
  intro i
  exact ⟨.inr (trialAt L j x,i),rfl,rfl,h (.inl (some x)),fun q =>
    h (.inr (.inr (x,i),q))⟩

theorem active_w (L : J → Row V) (j : J) : activeTest L j (Wsite L j) := by
  exact ⟨.inr (.inr false),rfl⟩

theorem active_t (L : J → Row V) (j : J) : activeTest L j (Tsite L j) := by
  exact ⟨.inr (.inr true),rfl⟩

end BoundaryDomains.Compiler
