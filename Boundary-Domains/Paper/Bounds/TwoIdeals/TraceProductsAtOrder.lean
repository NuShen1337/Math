import Paper.Bounds.TwoIdeals.LiftedClasses

/-! # One simultaneous lift and the traces of all words -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}
variable {A B : Family D}

theorem lift_words {V : Type} (Y : V → Family D)
    (ha : ∀ v, TraceNull (star (Y v) - Y v)) (hi : ∀ v, TraceNull (Y v * Y v - Y v)) :
    ∃ P : V → Family D, (∀ i v, IsProjection ((P v).val i)) ∧
      (∀ v, TraceNull (Y v-P v)) ∧
      ∀ w : List V, TraceNull ((w.map Y).prod - (w.map P).prod) ∧
        Tendsto (fun i => Tracial.mean ((w.map Y).prod.val i) -
          Tracial.mean ((w.map P).prod.val i)) (D.ω : Filter D.index) (𝓝 0) := by
  choose P he hp using fun v => lift_class (ha v) (hi v)
  refine ⟨P,fun i v => hp v i,he,?_⟩
  intro w
  have hw : TraceNull ((w.map Y).prod - (w.map P).prod) := by
    induction w with
    | nil => simpa using trace_zero D
    | cons v w ih => simpa only [List.map_cons,List.prod_cons] using product_error (he v) ih
  refine ⟨hw,hw.means.congr ?_⟩
  intro i
  exact Tracial.mean_sub _ _

end BoundaryDomains.Bounds.TwoIdeals
