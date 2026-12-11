import Theoretical.Source.EncodedCoverSemantics
import Theoretical.Source.EncodedCoverLocal

/-! The full uniform incidence predicate includes the locally empty NO mask.
Both the mask and the repeated incidence are algorithms in the approved FP
closure; no complexity premise for the desired source map is introduced. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge RegularConstraintGame ProjectionCover ProjectionGameRepetition Classical
variable [NumEnc DinurAlpha]

/-- One global Boolean incidence algorithm, including the full-size zero branch. -/
def coverQuery (t : Nat) (z : List Bool) : Bool :=
  globallyLocal (querySource z) && coreQuery t z

theorem coverQuery_mem_FP (t : Nat) : (fun z => [coverQuery t z]) ∈ FP := by
  have hg : (fun z => [globallyLocal (querySource z)]) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp querySource_mem_FP globallyLocal_mem_FP)
      (fun z => by simp only [Function.comp_apply])
  have h := andBitFn_mem_FP hg (coreQuery_mem_FP t)
  apply mem_FP_of_eq h
  intro z
  simp only [andBit_singleton,coverQuery]

/-- This is the single predicate consumed by the checked NAND template compiler. -/
theorem coverQuery_pred (t : Nat) : FPPred (fun z => coverQuery t z=true) :=
  FPPred.of_flag (coverQuery_mem_FP t)

@[simp] theorem coverQuery_encodeQuery (t : Nat) (m : QueryMode t) (x : List Bool)
    (w : Fin (3*t) → Nat) :
    coverQuery t (encodeQuery t m x w) =
      if LocallySatisfiable (numberedData x) then coreQuery t (encodeQuery t m x w) else false := by
  classical
  simp only [coverQuery,querySource_encodeQuery]
  by_cases h : globallyLocal x=true
  · simp only [h,Bool.true_and,ite_eq_left ((globallyLocal_eq x).mp h)]
  · have hf : globallyLocal x=false := Bool.eq_false_iff.mpr h
    have hn : ¬ LocallySatisfiable (numberedData x) := fun hh => h ((globallyLocal_eq x).mpr hh)
    simp only [hf,Bool.false_and,ite_eq_right hn]

/-- Full source incidence with the exact local-empty branch. -/
theorem coverQuery_eq_incidence {V t : Nat} (g : Data V degree alphabet)
    (rows : Fin t → Edge V degree) (questions : Fin t → Fin (V*degree))
    (s : Finset (Fin (alphabet^t))) (a : AnswerChoice alphabet t)
    (x : List Bool) (w : Fin (3*t) → Nat)
    (hq : ∀ i, w (triplePos i 2)=(questions i).val)
    (hflat : ∀ i, w (triplePos i 0)*degree+w (triplePos i 1)=(rows i).1.val)
    (hendpoint : ∀ i,
      endpointNum ((rows i).2.1) x (w (triplePos i 0)) (w (triplePos i 1))=
        (endpoint g (rows i).1 (rows i).2.1).val)
    (hrel : ∀ i b c,
      diagonalBit x (w (triplePos i 0)) (w (triplePos i 1)) b c=g.constraint (rows i).1 b c) :
    let m : QueryMode t := ((fun i => (rows i).2.1),(fun i => (rows i).2.2),s,a)
    coverQuery t (encodeQuery t m x w) =
      if LocallySatisfiable (numberedData x) then
        incidence (repeated (game g (Fintype.card_pos (α := DinurAlpha))) t)
          (finFunctionFinEquiv (fun i => edgeIndex V degree (rows i))) s (semanticColumn questions a)
      else false := by
  dsimp only
  rw [coverQuery_encodeQuery,coreQuery_eq_incidence g rows questions s a x w hq hflat hendpoint hrel]

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.coverQuery_mem_FP
#print axioms NuSeal.Exploration.EncodedCover.coverQuery_eq_incidence
