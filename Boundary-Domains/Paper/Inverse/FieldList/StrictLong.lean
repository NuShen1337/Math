import Paper.Inverse.FieldCounts.StrictOptima
import Paper.Inverse.ScalarExtension.FieldMean
import Theoretical.Inverse.FieldList.ListLift

/-! # II.18.3. The rational write estimate with a single whole-space multiplier -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Factor Short
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable [Fintype J]

theorem field_at_multiple (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ Y : Table V m, (L j).value Y = eval Y (f j))
    (hm : 0 < m) (hk : copies F ∣ m) :
    (quota L (2^240) : ℝ) - optimum F (sharpGraph L (2^240)) (11*m) 0 ≤
      price F f m 0 := by
  obtain ⟨Y,hy,he⟩ := price_attained F f m 0
  obtain ⟨P,X,hp,hf,hr⟩ := field_witness L hk hy
  have hh := sharp_count L (2^240) (fun j => ((L j).value Y).rank) hr hf
  rw [← he]
  simp only [numerator,badCount_at_zero,← h]
  exact field_score (copy_fits hp (sharpName L _)) hm hh

theorem multiplier_positive (F : Coeff) : 0 < multiplier F := by
  cases F <;> decide

theorem copies_dvd_multiplier (F : Coeff) : copies F ∣ multiplier F := by
  cases F <;> decide

theorem original_strict_write [IndexOrder J] (siegel : SiegelFourSquares)
    (f : J → Expr V) (L : Fin (rows f).length → Row (Wires f))
    (h : ∀ j, ∀ Y : Table (Wires f) (m*multiplier F), (L j).value Y = eval Y (shorten f j))
    (hm : 0 < m) :
    (quota L (2^240):ℝ) - optimum F (sharpGraph L (2^240)) (11*(m*multiplier F)) 0 ≤
      price F f m 0 := by
  have hk := multiplier_positive F
  exact (field_at_multiple L _ h (Nat.mul_pos hm hk)
    (dvd_mul_of_dvd_right (copies_dvd_multiplier F) m)).trans
      (lifted_price f (field_mean siegel F) hk hm)

end BoundaryDomains.Compiler
