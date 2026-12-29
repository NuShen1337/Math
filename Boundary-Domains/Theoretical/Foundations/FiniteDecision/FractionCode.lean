import Theoretical.Foundations.FiniteDecision.PrefixCode
import Statement.Foundations.FiniteDecision.TermCode
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-! # Binary fields for reduced rational numbers -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem binary_prefix {s t : List Bool} :
    binary n ++ s = binary m ++ t ↔ n = m ∧ s = t := by
  unfold binary
  rw [field_prefix]
  refine ⟨fun h => ⟨?_,h.2⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩
  have he := congrArg List.length h.1
  simp only [List.length_ofFn] at he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n.size
  · have hm := hi.trans_eq he
    have hx := congrArg (fun l : List Bool => l[i]?) h.1
    simpa [hi,hm] using hx
  · have hv : n.size ≤ i := le_of_not_gt hi
    rw [Nat.testBit_eq_false_of_lt (Nat.size_le.mp hv),
      Nat.testBit_eq_false_of_lt (Nat.size_le.mp (he.ge.trans hv))]

theorem rat_prefix {q r : ℚ} {s t : List Bool} :
    ratCode q ++ s = ratCode r ++ t ↔ q = r ∧ s = t := by
  simp only [ratCode,List.append_assoc,binary_prefix]
  refine ⟨?_,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨Rat.ext (by omega) h₃,h₄⟩

end BoundaryDomains.FiniteTest
