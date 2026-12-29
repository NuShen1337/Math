import Theoretical.Foundations.GamePerfect.BipartiteRead
import Theoretical.Foundations.Saturation.PartitionMass

/-! # A zero average leaves no supported rejecting amplitude -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem Arena.amplitude_nonneg (G : Arena m n) (M N : Strategy m n d) (T : Square d)
    (x y : Fin m) (a b : Fin n) : 0 ≤ G.amplitude M N T x y a b := by
  rw [Arena.amplitude]
  split
  · exact energy_nonneg _
  · exact le_rfl

theorem Arena.zero_event (hT : T ≠ 0) (hl : G.vectorLoss M N T = 0)
    (hr : G.rejects x y a b) : M x a * T * (N y b)ᵀ = 0 := by
  rw [Arena.vectorLoss,div_eq_zero_iff,energy_zero] at hl
  have hz := hl.resolve_right hT
  have hn (i j) : 0 ≤ (G.weight i j:ℝ) * ∑ a, ∑ b, G.amplitude M N T i j a b :=
    mul_nonneg (G.weight_nonneg _ _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      G.amplitude_nonneg _ _ _ _ _ _ _)
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg fun j _ => hn i j)).mp hz x (mem_univ _)
  have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => hn x j)).mp hi y (mem_univ _)
  have hw : 0 < (G.weight x y:ℝ) := by exact_mod_cast hr.1
  have he := (mul_eq_zero.mp hj).resolve_left hw.ne'
  have ha := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg fun j _ => G.amplitude_nonneg M N T x y i j)).mp he a (mem_univ _)
  have hb := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    G.amplitude_nonneg M N T x y a j)).mp ha b (mem_univ _)
  simpa only [Arena.amplitude,hr.2,↓reduceIte,energy_zero] using hb

end BoundaryDomains.Saturation
