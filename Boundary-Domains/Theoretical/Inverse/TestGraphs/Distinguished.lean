import Statement.Inverse.TestGraphs.TransportData
import Theoretical.Inverse.Paths.PathSteps

/-! # The main coordinates one and two are never step coordinates -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (p : Row V)

theorem Row.before_free (x : Step p) : p.before x ≠ 1 ∧ p.before x ≠ 2 := by
  rcases p.parent_position x with h|h
  · rw [h]; decide
  · have h1 : (p.before x).val ≠ 1 := by omega
    have h2 : (p.before x).val ≠ 2 := by omega
    exact ⟨fun he => h1 (congrArg Fin.val he),fun he => h2 (congrArg Fin.val he)⟩

theorem Row.next_free (x : Step p) : p.axis x ≠ 1 ∧ p.axis x ≠ 2 := by
  have h := p.large x
  have h1 : (p.axis x).val ≠ 1 := by omega
  have h2 : (p.axis x).val ≠ 2 := by omega
  exact ⟨fun he => h1 (congrArg Fin.val he),fun he => h2 (congrArg Fin.val he)⟩

theorem Row.free (x : Use p) : (p.copy x).src ≠ 1 ∧ (p.copy x).src ≠ 2 ∧
    (p.copy x).dst ≠ 1 ∧ (p.copy x).dst ≠ 2 := by
  have ha := p.before_free x.1
  have hb := p.next_free x.1
  rw [copy,directed]
  split
  · exact ⟨hb.1,hb.2,ha⟩
  · exact ⟨ha.1,ha.2,hb⟩

theorem Row.variable_bound : p.variables.card ≤ 8 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  exact (Fintype.card_subtype_le _).trans p.step_card

theorem Row.use_bound : Fintype.card (Use p) ≤ 8 := by
  exact (Fintype.card_subtype_le _).trans p.step_card

theorem Row.source_var (x : Use p) :
    source (p.letter x.val) = some (p.var x) := by
  exact (Option.some_get x.property).symm

end BoundaryDomains.Compiler
