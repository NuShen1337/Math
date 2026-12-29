import Theoretical.Inverse.RectangularPins.EvaluatePins
import Theoretical.Inverse.RectangularPins.FillMatrix

/-! # Vanishing of the finite rational list on the chosen extension -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  [Fintype I] [Fintype J]

omit [Algebra ℂ R] in
theorem pin_rows_zero (p : Pin I J R k l u) (Z : Matrix I J R)
    (hz : Z*p.support=Z) (hy : p.cut=p.back*Z) (hL : p.lowᴴ*p.low=1)
    (hL' : copies k p.cut * p.low=p.low) (hU : p.highᴴ*p.high=copies k p.support) :
    ∀ i, p.residuals Z i = 0 := by
  intro i
  rw [Pin.residuals,hL,hU,hL',hz,hy,sub_self,sub_self,sub_self,sub_self,sub_self]
  rcases i with (i|i|i|i|i) <;> rfl

theorem pin_realization (F : FiniteFactor τ) {X : V → R} (hx : ∀ i, X i ∈ unitary R)
    (f : Matrix I J (Expr V)) (p : Pin I J R k l u)
    (h : ∀ i, p.residuals (f.map (ringValue (algebraMap ℂ R) X)) i = 0) :
    ∃ (q : PinKeys I J k l u → ℚ) (Y : Augmented V (PinKeys I J k l u) → R),
      Y ∘ Sum.inl = X ∧ (∀ i, Y i ∈ unitary R) ∧ ∀ i,
      ringValue (algebraMap ℂ R) Y
        ((pinFrom (fourLetters V q)).checks (f.map (rename Sum.inl)) i) = 0 := by
  obtain ⟨q,Y,hY,hu,he⟩ := fill_pin F hx p
  refine ⟨q,Y,hY,hu,fun i => ?_⟩
  change (ringValue (algebraMap ℂ R) Y ∘
    (pinFrom (fourLetters V q)).checks (f.map (rename Sum.inl))) i = 0
  rw [test_evaluation,original_values,hY,he]
  exact h i

end BoundaryDomains.RankRing
