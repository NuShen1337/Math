import Paper.Foundations.FiniteTestCompiler.PrintedOrders
import Paper.Foundations.FiniteTestFormula.FormulaAlgorithm
import Paper.Foundations.FiniteDecision.GraphMembership

/-! # Clocked many-one algorithms for the two fixed-order problems -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

theorem timed_reductions :
    ∃ g : Inversion → Graph, Transduces inversionCode (fun p => graphCode (g p)) ∧
      (∀ p, hardScores p (g p)) ∧
      ∀ real, Transduces graphCode (fun G => expressionCode (fixedFormula real G)) ∧
        (∀ p, yesInversion p ↔ reachesRatio real (g p)) ∧
        ∀ G, reachesRatio real G ↔ ZeroExists (fixedFormula real G) := by
  obtain ⟨g,hg,he⟩ := graph_algorithm
  exact ⟨g,hg,he,fun real => ⟨formula_algorithm real,fun p => (ratio_iff (he p) real).symm,
    fun G => ((fixed_real_query real).2 G).1⟩⟩

end BoundaryDomains.Bounded
