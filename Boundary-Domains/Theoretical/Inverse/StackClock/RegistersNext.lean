import Theoretical.Inverse.StackClock.DirectRegisters
import Theoretical.Inverse.StackClock.StackCross
import Theoretical.Inverse.Pullback.PullMany

/-! # Shifting the full run gives the next register without leaking other blocks -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Z' : ℕ → Table V d} (P X Y : Square (size d n))

theorem Window.paired (p : ℚ) (h : Window F M u n s r Z') :
    Paired (assembled p Z' n P X Y) =
    fun j => levels (fun t => combine (Z' t) (Z' (t+1)) j) n := by
  funext j
  rcases j with ⟨_|_,i⟩
  · rfl
  · change pull (split (assembled p Z' n P X Y)).tail (assembled p Z' n P X Y (letter i))=_
    rw [split_assembled,letter_read,tail_levels p _ _ (h.stop i)]
    rfl

theorem Window.first_term (p : ℚ) (h : Window F M u n s r Z') (hn : 0 < n) (i : I) :
    ‖value (assembled p Z' n P X Y) (wiring M p (.inl i))‖ ≤ s := by
  have he : trajectory (assembled p Z' n P X Y) 0=(fun j => copies (Z' 0 j) n) := by
    funext j
    rw [trajectory,split_assembled,letter_read,readAt,scan_zero,head_levels]
    exact fun hh => (hn.ne' hh).elim
  rw [wire_first,he,copies_eval]
  exact copies_small (h.first _) _

theorem Window.commutes (p : ℚ) (h : Window F M u n s r Z') (i : Bool × V) :
    value (assembled p Z' n P X Y) (wiring M p (.inr (.inr (.inl i)))) = 0 := by
  rw [wire_cross,split_assembled,h.paired,stack_commute,sub_self]

end BoundaryDomains.Controller
