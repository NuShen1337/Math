import Paper.Inverse.SharedScore.GlobalWitness
import Paper.Inverse.GraphScore.GateForward
import Paper.Inverse.Window.FullScore

/-! # Full-score witnesses at arbitrary tolerance and the forward price inequality -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

open Short Program

variable (L : J → Row V)

theorem global_threshold {Y : Table V m} (hy : Feasible F Y)
    (hm : 0 < m) (hz : 0 ≤ z) (hn : ∀ j, ‖(L j).value Y‖ ≤ z) :
    ∃ P : Table (GlobalGraph L) (11*m), Fits .complex (globalEdge L) z P ∧
      score P = globalQuota L := by
  obtain ⟨P,hp,he⟩ := global_realize L hy hz
  rw [no_large_values hn,Nat.mul_zero,Nat.add_zero] at he
  exact ⟨P,hp,score_saturation (by positivity) he⟩

theorem global_price (f : J → Expr V) (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 ≤ z) :
    (globalQuota L : ℝ) - optimum .complex (globalEdge L) (11*m) z ≤
      price .complex f m z := by
  obtain ⟨X,hx,he⟩ := price_attained .complex f m z
  rw [← he,← realized_count L f h]
  exact global_bound L hx hm hz

end BoundaryDomains.Compiler
