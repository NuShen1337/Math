import Theoretical.Foundations.FiniteTestAssembly.ExpandCost
import Theoretical.Foundations.FiniteTestAssembly.ExpandOutput
import Theoretical.Inverse.Shortening.ShortPrice

/-! # Uniform control of the price without a dependence on the number of replicas -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

variable [Fintype I] [Fintype J]

theorem family_price (F : Coeff) (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    price F (family q L) d (factor L*t) ≤ price F (sectionLaws q L) d t := by
  obtain ⟨Z,hz,he⟩ := price_attained F (sectionLaws q L) d t
  obtain ⟨X,Y,rfl⟩ := unlink Z
  have hx : Feasible F X := fun v => hz (.inl v)
  rw [← he]
  refine (price_le _ _ hx).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (summed_defects q L X Y hx ht)) (by positivity)

theorem family_limit : limiting .complex (family q L) ≤ limiting .complex (sectionLaws q L) :=
  transport_limit (zero_lt_one.trans_le (factor_one L)) (family_price q L .complex)

theorem family_zero (h : HasModel .complex (family q L) d) :
    price .complex (sectionLaws q L) d 0 = 0 := by
  obtain ⟨Z,hz,he⟩ := family_lift q L h
  refine le_antisymm ((price_le _ _ hz).trans ?_) (price_nonneg _ _ _ _)
  rw [he,Nat.cast_zero,zero_div]

end BoundaryDomains.Template
