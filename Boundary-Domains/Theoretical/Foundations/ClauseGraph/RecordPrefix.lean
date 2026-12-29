import Statement.Foundations.ClauseGraph.OccurrenceCode
import Theoretical.Foundations.FiniteDecision.FractionCode
import Theoretical.Foundations.FiniteDecision.GraphCode

/-! # The formula and graph-query encodings are both injective -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective FiniteTest
open scoped Classical

theorem literal_prefix {a b : Literal} {s t : List Bool} :
    literalWord a ++ s = literalWord b ++ t ↔ a = b ∧ s = t := by
  cases a
  cases b
  simp only [literalWord,List.cons_append,List.cons.injEq,field_prefix,Prod.mk.injEq]
  tauto

theorem record_injective {a b : List Literal}
    (h : a.flatMap literalWord = b.flatMap literalWord) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [literalWord]
  | cons x a ih =>
    cases b with
    | nil => simp [literalWord] at h
    | cons y b =>
      rw [List.flatMap_cons,List.flatMap_cons,literal_prefix] at h
      rw [h.1,ih h.2]

theorem formula_injective : Function.Injective formulaCode := by
  rintro ⟨n,l⟩ ⟨m,k⟩ h
  simp only [formulaCode,unit_prefix] at h
  obtain ⟨rfl,h⟩ := h
  rw [List.ofFn_inj.mp (record_injective h)]

theorem query_injective (z : ℚ) : Function.Injective (queryCode z) := by
  rintro ⟨G,t⟩ ⟨H,r⟩ h
  simp only [queryCode,unit_prefix,rat_prefix,true_and] at h
  exact Prod.ext (graph_injective h.2) h.1

end BoundaryDomains.ThreeCNF
