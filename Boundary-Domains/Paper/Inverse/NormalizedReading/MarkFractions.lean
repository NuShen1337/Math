import Theoretical.Inverse.ActualControls.SelectCopies
import Paper.Inverse.Window.CapFormula
import Theoretical.Inverse.Readout.ReadBoth

/-! # The local deficits are the actual normalized losses of one set of representatives -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Gauge Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}
variable [Fintype J] {L : J → Row V}

theorem mark_fractions {T : Table (Light L) d} (h : Fits F (lightGraph L) z T)
    (hd : 0 < d) (hz : 0 ≤ z) (ht : z ≤ 1/40) :
    ∃ P : Table (Node L) d, Fits F (finish L) z P ∧
      (∀ w, ∃ i, occurrence L i = occurrence L w ∧
        T i = P (occurrence L w) ∧ (T w).rank ≤ (T i).rank) ∧
      (∀ j, (missing L P j:ℝ)/d = ∑ b : Bill (L j),
        (1-(totalRank (P ∘ (setup L).layout.label (markAt L j b)):ℝ)/d)) ∧
      (∀ j b, 0 ≤ 1-(totalRank (P ∘ (setup L).layout.label (markAt L j b)):ℝ)/d) ∧
      ∑ j, (missing L P j:ℝ)/d ≤ amount L - score T := by
  obtain ⟨P,hp,hw,hs⟩ := actual_representatives (E:=finish L) (f:=occurrence L) hz h
  have hn : 10*z < 1 := by linarith
  have hc : Fits F (setup L).control z P :=
    ⟨hp.proj,hp.coeff,fun i j hv => hp.edge i j (Or.inl hv)⟩
  have hh b := mark_cap (layout_fits hc) hn b
  have he (b) : (markLost (setup L).layout P b:ℝ)/d =
      1-(totalRank (P ∘ (setup L).layout.label b):ℝ)/d := by
    rw [markLost,Nat.cast_sub (hh b),sub_div,div_self (by positivity)]
  refine ⟨P,hp,hw,fun j => ?_,fun j b => ?_,?_⟩
  · rw [missing,Nat.cast_sum,Finset.sum_div]
    exact sum_congr rfl fun b _ => he _
  · rw [← he]
    positivity
  rw [← Finset.sum_div,← Nat.cast_sum]
  have hu := control_sum hc hn
  have hr : (totalRank (P ∘ occurrence L):ℝ) + totalLoss L P = amount L * (d:ℝ) :=
    by exact_mod_cast hu
  change (totalLoss L P:ℝ)/d ≤ _
  refine le_trans ?_ (sub_le_sub_left hs _)
  rw [score,le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity),add_comm]
  exact hr.le

end BoundaryDomains.Compiler
