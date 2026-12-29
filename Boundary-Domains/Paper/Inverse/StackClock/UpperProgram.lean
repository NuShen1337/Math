import Theoretical.Inverse.StackClock.OutPrice
import Paper.Inverse.ScalarExtension.FieldMean

/-! # Finite paths attain the discounted price in the infimum over orders -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable [Fintype I] [Fintype J] [Fintype V]

theorem upper_with_mean (hm : 0 < m) (hav : Factor.AverageOrder F m) (k : ℕ) (hu : UnitStream u)
    (hs : 0 ≤ s) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    (h : ∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 < r →
      ∃ d : ℕ, 0 < d ∧ ∃ Z : ℕ → Table V d, Window F M u n s r Z) :
    best F (program M p k) s ≤ 2+debit p u := by
  by_contra! he
  let r := (best F (program M p k) s-(2+debit p u))/3
  have hr : 0 < r := by unfold r; linarith
  obtain ⟨n,hn,ha⟩ := price_height ((k+4000)*Fintype.card (Wire V I J)*2) hr
  obtain ⟨d,hd,Z,hz⟩ := h n hn r hr
  have hv := hz.price hu hs hr.le hp hp' hn hd ha hav hm
  unfold r at hv
  linarith

theorem program_upper (siegel : Factor.SiegelFourSquares) (k : ℕ) (hu : UnitStream u)
    (hs : 0 ≤ s) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    (h : ∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 < r →
      ∃ d : ℕ, 0 < d ∧ ∃ Z : ℕ → Table V d, Window F M u n s r Z) :
    best F (program M p k) s ≤ 2+debit p u := by
  exact upper_with_mean (m:=Factor.multiplier F) (by cases F <;> decide)
    (Factor.field_mean siegel _) k hu hs hp hp' h

end BoundaryDomains.Controller
