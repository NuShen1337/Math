import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.SafeZone.PromiseEvaluation
import Paper.Foundations.SafeZone.ZoneReadout
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # Equivalence between soft evaluation and solving the promised gap -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem Measures.gap_solver (U : UnitGraph) (ha : Measures X Graph.a)
    (q : Computes Zero query) : GapSolver U X := by
  have hv : Run X (fun T : Graph => value (T,1,0)) :=
    Run.id.finite_value (.const 1) (.const 0) q
  have hg := ha.sub hv.measure
  have hc : Measures X (fun _ : Graph => (1/2:ℝ)) := by
    exact (Measures.const (1/2:ℚ)).ext (fun _ => by push_cast; rfl)
  refine ⟨_,_,hc.lt hg,hg.lt hc,fun T ht => ?_⟩
  have he : T.a - (value (T,1,0):ℝ) = T.v := by
    rw [UnitGraph.zone_order_one ht,Graph.gap]
  rw [he]
  constructor <;> intro h <;> constructor <;> linarith

theorem promise_evaluation (U : UnitGraph) (r : RealInput.Ordinary) :
    GapSolver U X ↔ Measures X Graph.a := by
  exact ⟨fun h => h.measure,fun h => h.gap_solver U (RealInput.finite_order r)⟩

end BoundaryDomains.Effective
