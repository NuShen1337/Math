import Theoretical.Foundations.FiniteDecision.FractionCode
import Theoretical.Foundations.FiniteDecision.VariableCode

/-! # Unique decoding and length of a polynomial expression -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem term_prefix {x y : Term} {s t : List Bool} :
    expressionCode x ++ s = expressionCode y ++ t → x = y ∧ s = t := by
  induction x generalizing y s t with
  | coord i =>
    cases y <;> simp [expressionCode,key_prefix]
  | const q =>
    cases y <;> simp [expressionCode,rat_prefix]
  | plus a b ha hb | times a b ha hb =>
    cases y <;> simp [expressionCode,List.append_assoc]
    intro h
    have hx := ha h
    have hy := hb hx.2
    simp [hx.1,hy.1,hy.2]

theorem expression_injective : Function.Injective expressionCode := by
  intro a b h
  exact (term_prefix (congrArg (fun l : List Bool => l ++ []) h)).1

theorem expression_size (e : Term) :
    (expressionCode e).length ≤ 8 * e.weight literalSize := by
  induction e with
  | coord i =>
    obtain ⟨k,a,b,i,j,c⟩ := i
    simp only [expressionCode,keyCode,List.length_append,List.length_cons,List.length_nil,
      unit_length,Term.weight]
    omega
  | const q =>
    simp only [expressionCode,List.length_append,List.length_cons,List.length_nil,
      Term.weight,literalSize]
    omega
  | plus _ _ _ _ | times _ _ _ _ =>
    simp only [expressionCode,List.length_append,List.length_cons,List.length_nil,Term.weight]
    omega

end BoundaryDomains.FiniteTest
