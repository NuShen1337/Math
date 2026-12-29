import Paper.Inverse.Window.SmallWindow
import Paper.Inverse.GraphScore.SharpPrice
import Paper.Inverse.GraphScore.LightPrice

/-! # Full-score witnesses and the equality case in the score cap -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J]

theorem no_large_values {Y : Table V m} (hn : ∀ j, ‖(L j).value Y‖ ≤ z) :
    shortCount L Y z = 0 := by
  exact Finset.sum_eq_zero fun j _ => badCount_zero (hn j)

theorem full_threshold {Y : Table V m} (B : ℕ) (hy : Program.Feasible F Y)
    (hm : 0 < m) (hz : 0 ≤ z) (hn : ∀ j, ‖(L j).value Y‖ ≤ z) :
    ∃ P : Table (Sharp L B) (11*m), Fits .complex (sharpGraph L B) z P ∧
      score P = quota L B := by
  obtain ⟨P,hp,he⟩ := sharp_realize L B hy hz
  rw [no_large_values hn,Nat.mul_zero,Nat.add_zero] at he
  exact ⟨P,hp,score_saturation (by positivity) he⟩

theorem light_threshold {Y : Table V m} (hy : Program.Feasible F Y)
    (hm : 0 < m) (hz : 0 ≤ z) (hn : ∀ j, ‖(L j).value Y‖ ≤ z) :
    ∃ P : Table (Light L) (11*m), Fits .complex (lightGraph L) z P ∧
      score P = amount L := by
  obtain ⟨P,hp,he⟩ := light_realize L hy hz
  rw [no_large_values hn,Nat.add_zero] at he
  exact ⟨P,hp,score_saturation (by positivity) he⟩

theorem no_control_loss {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (h : Fits F (sharpEdge L) z (Sum.elim P X)) (hz : 0 ≤ z) (ht : z ≤ 1/32768)
    (hm : 0 < m) {B : ℕ} (hb : 564982 < B)
    (hs : (quota L B : ℝ) ≤ score (Sum.elim P X ∘ sharpName L B)) :
    totalLoss L P = 0 := by
  rw [score,le_div_iff₀ (by positivity)] at hs
  have he : quota L B * (11*m) ≤ totalRank (Sum.elim P X ∘ sharpName L B) := by
    exact_mod_cast hs
  have hh := sharp_account h hz ht B hb.le
  have h0 : (B-564982)*totalLoss L P = 0 := by omega
  exact (Nat.mul_eq_zero.mp h0).resolve_left (by omega)

end BoundaryDomains.Compiler
