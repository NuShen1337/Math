import Paper.Inverse.FieldList.StrictLong

/-! # Both rank comparisons and the strict infimum for the original list -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Factor Short
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable [Fintype J]

theorem strict_long [IndexOrder J] (siegel : SiegelFourSquares)
    (f : J → Expr V) (L : Fin (rows f).length → Row (Wires f))
    (h : ∀ j, ∀ {n : ℕ} (Y : Table (Wires f) n), (L j).value Y = eval Y (shorten f j))
    (H : SimpleGraph (Sharp L (2^240)))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (sharpGraph L (2^240)) d z)
    (F : Coeff) :
    (∀ m, 0 < m → price F f (m*copies F) 0 ≤ (quota L (2^240):ℝ) -
      optimum F H.Adj (11*m) 0) ∧
    (∀ m, 0 < m → (quota L (2^240):ℝ) - optimum F H.Adj (11*(m*multiplier F)) 0 ≤
      price F f m 0) ∧ (quota L (2^240):ℝ) - strict F H.Adj = best F f 0 := by
  have hr (m) (hm : 0 < m) : price F f (m*copies F) 0 ≤ (quota L (2^240):ℝ) -
      optimum F H.Adj (11*m) 0 := by
    rw [he]
    exact original_strict_read f L (fun j => h j) hm
  have hw (m) (hm : 0 < m) : (quota L (2^240):ℝ) -
      optimum F H.Adj (11*(m*multiplier F)) 0 ≤ price F f m 0 := by
    rw [he]
    exact original_strict_write siegel f L (fun j => h j) hm
  exact ⟨hr,hw,strict_of_comparisons _ _ f (copies_pos F) (multiplier_positive F) hr hw⟩

theorem strict_graph (siegel : SiegelFourSquares) (f : J → Expr V) :
    ∃ L : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (Sharp L (2^240)),
      ∀ F, (∀ m, 0 < m → price F f (m*copies F) 0 ≤ (quota L (2^240):ℝ) -
        optimum F H.Adj (11*m) 0) ∧
      (∀ m, 0 < m → (quota L (2^240):ℝ) - optimum F H.Adj (11*(m*multiplier F)) 0 ≤
        price F f m 0) ∧ (quota L (2^240):ℝ) - strict F H.Adj = best F f 0 := by
  obtain ⟨L,h⟩ := short_rows f
  obtain ⟨H,he⟩ := sharp_simple L (2^240)
  exact ⟨L,H,strict_long siegel f L h H he⟩

end BoundaryDomains.Compiler
