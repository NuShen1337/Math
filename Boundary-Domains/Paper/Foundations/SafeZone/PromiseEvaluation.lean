import Paper.Foundations.SafeZone.PromiseLower
import Paper.Foundations.Safe.MeasureEnvelope

/-! # Readout from a solver with no requirements outside the promise -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem GapSolver.measure {U : UnitGraph} (h : GapSolver U X) : Measures X Graph.a := by
  obtain ⟨yes,no,hy,hn,h⟩ := h
  exact measure_cuts
    (lower_promise (U:=U) hy (fun G hz he => ((h G hz).1 he).2)
      (fun G hz he => ((h G hz).2 he).1))
    (upper_promise (U:=U) hn (fun G hz he => ((h G hz).1 he).1)
      (fun G hz he => ((h G hz).2 he).2))

end BoundaryDomains.Effective
