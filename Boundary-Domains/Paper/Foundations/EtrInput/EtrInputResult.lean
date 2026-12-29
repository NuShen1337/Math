import Paper.Foundations.EtrInput.BinaryHardness
import Paper.Foundations.FiniteTape.FiniteAlphabetEtr

/-! # Fixed-order completeness from ordinary binary ETR-INV -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

open Effective FiniteTape Template

theorem named_complete (h : OrdinaryInversion) (real : Bool) :
    CompleteExistsReal (ratioProblem real) ∧
    ReducesWithFiniteStacks (ratioProblem real) equations ∧
    ∀ P, ReducesWithFiniteStacks P equations → ReducesWithFiniteStacks P (ratioProblem real) := by
  obtain ⟨hc,hr,_⟩ := fixed_etr_complete (inversion_input h)
  have hq : CompleteExistsReal (ratioProblem real) := by
    cases real
    · exact hc
    · exact hr
  refine ⟨hq,(pipeline_iff _ _).mp (Reduces.trans hq.1 name_reduction),fun P hp => ?_⟩
  obtain ⟨_,_,_,ht⟩ := compiled_reduction
  exact (pipeline_iff _ _).mp (((pipeline_iff _ _).mpr hp).trans
    ((source_step h).trans (index_reduction.trans (ht real))))

theorem named_tables :
    BinaryMachine write inversionCode compact ∧
    ∃ g : Inversion → Graph, BinaryMachine inversionCode graphCode g ∧
      ∀ p : Rows, let T := g (compact p)
        ReplicaOutput (compact p) T ∧
          (∀ d, 0 < d →
            ((T.n / (11:ℝ) ≤ optimum .complex T.G.Adj d 0 ↔ satisfies p ∧ 11 ∣ d) ∧
            (T.n / (11:ℝ) ≤ optimum .real T.G.Adj d 0 ↔ satisfies p ∧ 22 ∣ d))) ∧
          (¬satisfies p → soft .complex T.G.Adj < T.n / (11:ℝ)) := by
  obtain ⟨g,hg,hp,_⟩ := compiled_reduction
  refine ⟨index_machine,g,hg,fun p => ?_⟩
  obtain ⟨ho,ht,hu⟩ := hp (compact p)
  exact ⟨ho,fun d hd => ⟨(ht d hd).1.trans (and_congr_left' (compaction p).symm),
    (ht d hd).2.trans (and_congr_left' (compaction p).symm)⟩,fun hs =>
    hu (mt (compaction p).mpr hs)⟩

end BoundaryDomains.EtrInput
