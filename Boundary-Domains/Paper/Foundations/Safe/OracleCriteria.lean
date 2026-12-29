import Paper.Foundations.Safe.LowReduction
import Paper.Foundations.EffectiveCuts.SoftTest
import Paper.Foundations.Safe.MeasureEnvelope

/-! # Endpoint evaluators and strict comparison signals -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem soft_co_low (q : Computes Zero query) (hx : Run X jump) :
    Measures X Graph.a ↔ Lists X (fun p => ¬Low p) := by
  constructor
  · intro ha
    exact ha.lower.ext (fun _ => not_le.symm)
  · intro hn
    exact measure_cuts (hn.ext (fun _ => not_le)) ((soft_upper q).swap hx)

theorem soft_co_perfect (q : Computes Zero query) (hx : Run X jump) :
    Measures X Graph.a ↔ Lists X (fun p => ¬Perfect p) := by
  constructor
  · intro ha
    exact (ha.comp Run.fst).ne Run.snd.measure
  · exact fun h => (soft_co_low q hx).mpr (low_perfect.compl.pull h)

theorem soft_co_equality (q : Computes Zero query) (hx : Run X jump) :
    Measures X Graph.a ↔ Lists X (fun T => ¬Equality T) := by
  constructor
  · intro ha
    exact (ha.ne (measure_strict q hx)).ext (fun T => by
      rw [Equality,Graph.gap,sub_eq_zero])
  · exact fun h => (soft_co_low q hx).mpr (low_equality.compl.pull h)

end BoundaryDomains.Effective
