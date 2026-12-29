import Paper.Inverse.RectangularPins.PinBounds
import Theoretical.Inverse.RectangularPins.EvaluatePins
import Theoretical.Inverse.RectangularPins.SumRowRanks
import Paper.Inverse.ImaginaryTrace.MeanParts

/-! # Normalized support rank on an arbitrary finite assignment -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Fintype I] [Fintype J]

theorem finite_pin_rows (X : Table V d) (p : Pin I J (Expr V) k l u)
    (Z : Matrix I J (Expr V)) :
    eval X ∘ p.checks Z = (p.map (eval X)).residuals (Z.map (eval X)) := by
  rw [show eval X = ringValue (algebraMap ℂ (Square d)) X from
    funext (Moment.matrix_expression X),test_evaluation]

omit [Fintype I] [Fintype J] in
theorem finite_original (X : Table (V ⊕ K) d) (Z : Matrix I J (Expr V)) :
    (Z.map (rename Sum.inl)).map (eval X) = Z.map (eval (X ∘ Sum.inl)) := by
  rw [show eval X = ringValue (algebraMap ℂ (Square d)) X from
    funext (Moment.matrix_expression X),original_values,
    ← show eval (X ∘ Sum.inl) = ringValue (algebraMap ℂ (Square d)) (X ∘ Sum.inl)
      from funext (Moment.matrix_expression _)]

theorem evaluate_rank_pin {s ε : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hl : s-ε < (l:ℝ)/k) (hu : (u:ℝ)/k < s+ε)
    (p : Pin I J (Expr (V ⊕ K)) k l u) (f : Matrix I J (Expr V)) (X : Table (V ⊕ K) d) :
    |((flat (f.map (eval (X ∘ Sum.inl)))).rank:ℝ)/d - s| <
      ε + ((∑ i, (eval X (p.checks (f.map (rename Sum.inl)) i)).rank : ℕ):ℝ)/d := by
  have h := finite_pin_rows X p (f.map (rename Sum.inl))
  rw [finite_original] at h
  have hi := total_distance hd hk hl hu (p.map (eval X)) (f.map (eval (X ∘ Sum.inl)))
  rw [← sum_pin_cost,← h] at hi
  exact hi

end BoundaryDomains.RankRing
