import Statement.Inverse.Paths.PathData

/-! # Distinct supports on the eight step axes -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (p : Row V)

theorem Row.step_card : Fintype.card (Step p) ≤ 8 := by
  simpa [Step,Fintype.card_sigma] using p.budget

theorem Row.axis_injective : Function.Injective p.axis := by
  intro x y h
  have hn : p.number x = p.number y :=
    Fin.ext (Nat.add_left_cancel (show 3 + (p.number x).val = 3 + (p.number y).val
      from congrArg Fin.val h))
  exact (orderedIndex (Step p)).injective (Fin.ext (congrArg (@Fin.val 8) hn))

theorem Row.large (x : Step p) : 3 ≤ (p.axis x).val := by
  exact Nat.le_add_right 3 _

theorem Row.nonzero (x : Step p) : p.axis x ≠ 0 := by
  intro he
  have h := p.large x
  rw [he] at h
  exact (by decide : ¬3 ≤ (0:Axis).val) h

theorem Row.rooted_injective : Function.Injective p.rooted := by
  rintro (_|x) (_|y) h
  · rfl
  · exact (p.nonzero _ h.symm).elim
  · exact (p.nonzero _ h).elim
  · exact congrArg some (p.axis_injective h)

theorem Row.out_injective : Function.Injective p.out := by
  intro i j he
  exact congrArg Sigma.fst (p.axis_injective he)

theorem Row.parent (x : Step p) : p.before x ≠ p.axis x := by
  intro he
  have hx := p.rooted_injective (show p.rooted (p.prev x) = p.rooted (some x) from he)
  rw [prev] at hx
  split at hx
  · have ht := congrArg (fun y : Step p => y.2.val) (Option.some.inj hx)
    exact Nat.succ_ne_self _ ht
  · contradiction

theorem Row.parent_position (x : Step p) : p.before x = 0 ∨ 3 ≤ (p.before x).val := by
  rw [before]
  cases p.prev x with
  | none => exact Or.inl rfl
  | some y => exact Or.inr (p.large _)

theorem Row.count_path : p.path.card = 1 + Fintype.card (Step p) := by
  rw [path,Finset.card_image_of_injective _ p.rooted_injective,Finset.card_univ,
    Fintype.card_option,Nat.add_comm]

theorem Row.count_ends : p.ends.card = p.terms := by
  rw [ends,Finset.card_image_of_injective _ p.out_injective,Finset.card_univ,Fintype.card_fin]

theorem Row.mem_path (x : Option (Step p)) : p.rooted x ∈ p.path := by
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem Row.mem_ends (a : Fin p.terms) : p.out a ∈ p.ends := by
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

end BoundaryDomains.Compiler
