import Statement.Bounds.Panel.PanelSymbols
import Theoretical.Bounds.Calibration.Multiplication
import Theoretical.Bounds.Incidence.StarGram

/-! # Reading the signed sum as a single cross Gram block -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : ProductList L J} {X : Table L s}

theorem left_length [Fintype J] (S : ProductList L J) :
    lengthOf (rules S) (.inr false) = Fintype.card J := by
  rw [lengthOf,Fintype.sum_option]
  have he (j : J) :
      (if S.pivot = j then 1 else 0 : ℕ) +
        (if (rules S).branch (.inr false) (some j) = none then 0 else 1 : ℕ) = 1 := by
    by_cases h : j = S.pivot <;> simp [rules,branches,h,Ne.symm]
  have hs := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    smul_eq_mul,mul_one] at hs
  simpa only [show (rules S).branch (.inr false) none = none from rfl,ite_true,zero_add] using hs

theorem right_length [Fintype J] (S : ProductList L J) :
    lengthOf (rules S) (.inr true) = Fintype.card J + 1 := by
  rw [lengthOf,Fintype.sum_option]
  simp [rules,branches,Nat.add_comm]

theorem left_shape (hx : Action F S X) (j : J) :
    shape (rules S) (uniform (Option J) X) (.inr false) (some (some j)) =
      Reader.flip (S.sign j) 1 := by
  by_cases e : j = S.pivot
  · subst j
    simp [shape,rules,origin,S.positive,Reader.flip]
  · simp [shape,rules,origin,branches,e,Ne.symm e,uniform,hx.unit]

theorem right_shape (S : ProductList L J) (X : Table L s) (j : J) :
    shape (rules S) (uniform (Option J) X) (.inr true) (some (some j)) = X (S.letter j) := by
  simp [shape,rules,origin,branches,uniform,Reader.flip]

theorem left_zero (S : ProductList L J) (X : Table L s) :
    shape (rules S) (uniform (Option J) X) (.inr false) (some none) = 0 := by
  simp [shape,rules,origin,branches]

theorem column_pair [Fintype J] {Z : Stage J → Block ℂ d s}
    (hz : Box F Z) (hx : Action F S X) :
    (leftCol S Z X)ᴴ * (rightCol S Z X) = bill S X := by
  rw [leftCol,rightCol,hz.product,Fintype.sum_option,Fintype.sum_option]
  have he (j : J) : (Reader.flip (S.sign j) (1 : Square s))ᴴ * X (S.letter j) =
      Reader.flip (S.sign j) (X (S.letter j)) := by
    cases h : S.sign j <;> simp [Reader.flip]
  simp only [left_shape hx,right_shape,he,left_zero,show
    shape (rules S) (uniform (Option J) X) (.inr false) none = 0 from rfl,conjTranspose_zero,
    zero_mul,zero_add,bill]

end BoundaryDomains.Bounds.Panels
