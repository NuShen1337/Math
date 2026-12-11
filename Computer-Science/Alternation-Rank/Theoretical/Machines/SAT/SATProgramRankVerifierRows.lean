import Theoretical.Machines.SAT.SATProgramRankVerifierSetup
import Theoretical.Machines.SAT.SATProgramCertifyRowsTM

namespace NPOracle.SATProgramRankVerifierTM

open Turing SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

private abbrev nativeArchive (G : Generator) : SATProgramCertifyRowsTM.Stack G :=
  .inl (SATProgramCertifyTranscriptTM.archive G)

private theorem unaliased (G : Generator) (k : SATProgramCertifyRowsTM.Stack G)
    (notSource : k ≠ nativeArchive G) (notWidth : k ≠ .inr .width) : rowSlot G k = .inr (.inr (.inr k)) := by
  rcases k with ((k|k)|k)
  · rcases k with (k|k)
    · cases k with
      | source j => cases j <;> first | rfl | exact False.elim (notSource rfl)
      | _ => rfl
    · rfl
  · rfl
  · cases k <;> first | rfl | exact False.elim (notWidth rfl)

theorem rows_inj (G : Generator) : Function.Injective (rowsPhase G).slot := by
  intro k j h
  change rowSlot G k = rowSlot G j at h
  by_cases a : k = nativeArchive G <;> by_cases b : k = .inr .width <;>
    by_cases c : j = nativeArchive G <;> by_cases d : j = .inr .width
  all_goals
    first
    | exact (a.trans c.symm)
    | exact (b.trans d.symm)
    | subst k; subst j; cases h
    | subst k; rw [unaliased G j c d] at h; cases h
    | subst j; rw [unaliased G k a b] at h; cases h
    | rw [unaliased G k a b,unaliased G j c d] at h; exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))

def signsFinished (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (fields : List Bool) (n : Nat) : Tapes G :=
  StackPhaseLink.place (signsPhase G) (withWitness G raw witness c) (SATProgramRawSignsTM.success G fields n).stk

private theorem signs_here (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (fields : List Bool) (n : Nat) (k : SATProgramRawSignsTM.Stack G) :
    signsFinished G raw witness c fields n (.inr (.inr (.inl k))) = (SATProgramRawSignsTM.success G fields n).stk k :=
  StackPhaseLink.place_here (signsPhase G) (signs_inj G) _ _ k

private theorem rows_off (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (fields : List Bool) (n : Nat) (k : SATProgramCertifyRowsTM.Stack G) :
    signsFinished G raw witness c fields n (.inr (.inr (.inr k))) =
      withWitness G raw witness c (.inr (.inr (.inr k))) :=
  StackPhaseLink.place_other (signsPhase G) _ _ _ (by rintro ⟨j,e⟩; cases e)

private theorem witness_seed (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (fields : List Bool) (n : Nat) :
    StackPhaseLink.place (rowsPhase G) (signsFinished G raw witness c fields n)
      (SATProgramCertifyRowsTM.start G fields witness n).stk = signsFinished G raw witness c fields n := by
  have empty (k : SATProgramCertifyRowsTM.Stack G) (off : k ≠ .inr .witness) :
      signsFinished G raw witness c fields n (.inr (.inr (.inr k))) = [] := by
    have witnessOnly : withWitness G raw witness c (.inr (.inr (.inr k))) = afterShape G raw witness c (.inr (.inr (.inr k))) := by
      cases k with
      | inl k => rfl
      | inr k => cases k <;> first | rfl | exact False.elim (off rfl)
    exact (rows_off G raw witness c fields n k).trans
      (witnessOnly.trans (StackPhaseLink.place_other (shapePhase G) _ _ _ (by rintro ⟨j,e⟩; cases e)))
  refine StackPhaseLink.place_agrees (rowsPhase G) (rows_inj G) _ _ _ (fun k => ?_) (fun _ _ => rfl)
  rcases k with ((k|k)|k)
  · rcases k with (k|k)
    · cases k with
      | source j =>
        cases j with
        | source => exact signs_here G raw witness c fields n (SATProgramRawSignsTM.input G)
        | index => exact empty (.inl (.inl (.inl (.source .index)))) (by intro e; cases e)
        | history => exact empty (.inl (.inl (.inl (.source .history)))) (by intro e; cases e)
      | scratch j => exact empty (.inl (.inl (.inl (.scratch j)))) (by intro e; cases e)
      | target j => exact empty (.inl (.inl (.inl (.target j)))) (by intro e; cases e)
    · exact empty (.inl (.inl (.inr k))) (by intro e; cases e)
  · cases k <;> exact empty (.inl (.inr _)) (by intro e; cases e)
  · cases k with
    | width => exact signs_here G raw witness c fields n (SATProgramRawSignsTM.restoredWidth G)
    | witness => exact rows_off G raw witness c fields n (.inr .witness)
    | widthScratch => exact empty (.inr .widthScratch) (by intro e; cases e)
    | reversed => exact empty (.inr .reversed) (by intro e; cases e)

/-- The successful sign verifier's retained field stream and unary width
are used directly by the certificate scan. -/
theorem begin_rows (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (fields : List Bool) (n : Nat) :
    Runs G (StackPhaseLink.image (signsPhase G) (withWitness G raw witness c) (SATProgramRawSignsTM.success G fields n))
      (StackPhaseLink.image (rowsPhase G) (signsFinished G raw witness c fields n)
        (SATProgramCertifyRowsTM.start G fields witness n)) 1 := by
  apply one
  unfold StackPhaseLink.image
  rw [witness_seed]
  rfl

theorem bridge_rows (G : Generator) (raw witness : List Bool) (c : SATProgramShapeVerifierTM.Cfg)
    (fields : List Bool) (n : Nat) {a b : SATProgramCertifyRowsTM.Cfg G} {steps : Nat}
    (h : Nonempty (StateTransition.EvalsToInTime (SATProgramCertifyRowsTM.machine G).step a (some b) steps)) :
    Runs G (StackPhaseLink.image (rowsPhase G) (signsFinished G raw witness c fields n) a)
      (StackPhaseLink.image (rowsPhase G) (signsFinished G raw witness c fields n) b) steps :=
  StackPhaseLink.embed_run (rowsPhase G) (rows_inj G) (fun _ => rfl) (signsFinished G raw witness c fields n)
    (SATProgramCertifyRowsTM.instructions G) (instructions G) (fun _ => rfl) h

end

end NPOracle.SATProgramRankVerifierTM
