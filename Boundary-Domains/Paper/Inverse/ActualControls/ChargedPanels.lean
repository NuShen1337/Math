import Paper.Inverse.Recovery.SharpRecovery
import Theoretical.Inverse.ActualControls.SelectCopies

/-! # Saturation at each charged control clique, including shared names -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}
variable [Fintype J] {L : J → Row V}

theorem saturated_marks {P : Table (Node L) d} {X : Table J d}
    (h : Fits F (sharpEdge L) z (Sum.elim P X)) (ht : z ≤ 1/2^102)
    (hr : totalLoss L P = 0) :
    ∀ j b, totalRank (P ∘ (setup L).layout.label (markAt L j b)) = d := by
  intro j b
  have hb : markLost (setup L).layout P (markAt L j b) ≤ missing L P j :=
    single_le_sum (f:=fun c => markLost (setup L).layout P (markAt L j c))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hh : missing L P j ≤ totalLoss L P :=
    single_le_sum (f:=missing L P) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have he := mark_cap (layout_fits (sharp_control h))
    (show 10*z<1 by linarith) (markAt L j b)
  rw [markLost] at hb
  omega

theorem select_sharp {T : Table (Sharp L (2^240)) d}
    (h : Fits F (sharpGraph L (2^240)) z T) (hz : 0 ≤ z) :
    ∃ (P : Table (Node L) d) (X : Table J d),
      Fits F (sharpEdge L) z (Sum.elim P X) ∧
      (∀ w, ∃ i, sharpName L (2^240) i = sharpName L (2^240) w ∧
        T i = Sum.elim P X (sharpName L (2^240) w) ∧ (T w).rank ≤ (T i).rank) ∧
      score T ≤ score (Sum.elim P X ∘ sharpName L (2^240)) := by
  obtain ⟨Y,hy,hq,hv⟩ := actual_representatives (E:=sharpEdge L)
    (f:=sharpName L (2^240)) hz h
  let P := Y ∘ Sum.inl
  let X := Y ∘ Sum.inr
  have he : Y = Sum.elim P X := by funext i; cases i <;> rfl
  rw [he] at hy hq hv
  exact ⟨P,X,hy,hq,hv⟩

end BoundaryDomains.Compiler
