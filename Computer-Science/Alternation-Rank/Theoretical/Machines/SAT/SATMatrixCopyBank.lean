import Theoretical.Machines.SAT.SATMatrixCopyTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATMatrixTM

namespace NPOracle.SATMatrixCopyTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

def refuteTapes (G : Generator) (x : Input) (mask witness : List Bool) : SATRefuteTM.Tapes G
  | .inl k => SATClaimStepTM.ports G x.word [] [] witness k
  | .inr (.inl k) => (SATRefuteLocateTM.start x.coins x.answers x.coinWidth x.calls 0).stk k
  | .inr (.inr _) => mask

theorem refute_bank (G : Generator) (x : Input) (mask witness : List Bool) :
    (SATRefuteTM.start G x.word x.coins x.answers mask witness x.coinWidth x.calls).stk = refuteTapes G x mask witness := by
  have inj : Function.Injective (SATRefuteTM.maskPhase G).slot := by
    intro i j e; cases i <;> cases j <;> first | rfl | cases e
  apply StackPhaseLink.place_agrees _ inj
  · intro k; cases k <;> rfl
  · rintro (k | (k | u)) outside
    · exact (congrFun (SATClaimStepTM.occurrence_tapes G x.word [] [] witness) k).symm
    · rfl
    · exact False.elim (outside ⟨false,rfl⟩)

private theorem target_inj (G R : Generator) (second : Bool) :
    Function.Injective (fun k => slot G R second (.target k)) := by
  intro i j e
  cases second <;> cases i <;> cases j <;> first | rfl | cases e

theorem copy_inj (G R : Generator) (second : Bool) : Function.Injective (copyPhase G R second).slot := by
  intro i j e
  change slot G R second i = slot G R second j at e
  cases i with
  | source i =>
    cases j with
    | source j => cases i <;> cases j <;> first | rfl | cases e
    | scratch _ => cases e
    | target j => cases second <;> cases j <;> cases e
  | scratch i =>
    cases j with
    | source _ => cases e
    | scratch j => exact congrArg _ (Sum.inl.inj (Sum.inr.inj e))
    | target j => cases second <;> cases j <;> cases e
  | target i =>
    cases j with
    | source _ | scratch _ => cases second <;> cases i <;> cases e
    | target j => exact congrArg _ (target_inj G R second e)

def stage (G R : Generator) (x : Input) (yes mask witness : List Bool) (width : Nat) (second : Bool) : Tapes G R :=
  board G R x (if second then x else empty) empty yes mask witness width

def filled (G R : Generator) (x : Input) (yes mask witness : List Bool) (width : Nat) (second : Bool) : Tapes G R :=
  board G R x x (if second then x else empty) yes mask witness width

def beforeCopy (x : Input) : StackSnapshotTM.Cfg fields Cell :=
  StackSnapshotTM.ready fields (0,false) (raw x) (fun _ => []) (fun _ => [])

def afterCopy (x : Input) : StackSnapshotTM.Cfg fields Cell :=
  StackSnapshotTM.config fields none (raw x) (fun _ => []) (raw x)

private def scanTapes (G : Generator) (x : Input) (yes : List Bool) (width : Nat) :=
  SATClaimScanTM.bank G x.word yes width [] []
    (SATRowFeedTM.stream x.coins x.answers x.copies x.coinWidth x.calls)

private theorem scan_entry (G R : Generator) (x y z : Input) (yes mask witness : List Bool) (width : Nat)
    (k : SATClaimScanTM.Stack G) :
    board G R x y z yes mask witness width (.inl (.inl (.inr (.inl k)))) = scanTapes G y yes width k :=
  congrFun (SATClaimScanTM.start_bank G y.word y.coins y.answers yes y.copies y.coinWidth y.calls width) k

private theorem refute_entry (G R : Generator) (x y z : Input) (yes mask witness : List Bool) (width : Nat)
    (k : SATRefuteTM.Stack G) :
    board G R x y z yes mask witness width (.inl (.inr (.inl k))) = refuteTapes G z mask witness k :=
  congrFun (refute_bank G z mask witness) k

private theorem address (G R : Generator) (x y z : Input) (yes mask witness : List Bool) (width : Nat)
    (second : Bool) (k : Field) :
    board G R x y z yes mask witness width ((copyPhase G R second).slot (.target k)) =
      StackPhaseLink.encodeTape (copyPhase G R second) (.target k) (raw (if second then z else y) k) := by
  cases second
  · exact (scan_entry G R x y z yes mask witness width (scanSlot G k)).trans (by cases k <;> rfl)
  · cases k with
    | word =>
      exact (refute_entry G R x y z yes mask witness width (.inl (SATClaimStepTM.wordTape G))).trans
        (BitMachineCompose.init_at G.machine (SATClaimStepTM.wordCode G z.word))
    | coins => exact refute_entry G R x y z yes mask witness width (.inr (.inl .coins))
    | answers => exact refute_entry G R x y z yes mask witness width (.inr (.inl .answers))
    | coinWidth => exact refute_entry G R x y z yes mask witness width (.inr (.inl .coinWidth))
    | calls => exact refute_entry G R x y z yes mask witness width (.inr (.inl .calls))
    | copies => rfl

private theorem outside_scan (G R : Generator) (x : Input) (yes mask witness : List Bool) (width : Nat)
    (j : Stack G R) (no : ¬ ∃ k, (copyPhase G R false).slot k = j) :
    filled G R x yes mask witness width false j = stage G R x yes mask witness width false j := by
  rcases j with (((k | (k | u)) | k') | e)
  · rfl
  · refine (scan_entry G R x x empty yes mask witness width k).trans
      (Eq.trans ?_ (scan_entry G R x empty empty yes mask witness width k).symm)
    rcases k with ((k | ⟨a,b⟩) | k)
    · rcases k with (((k | u) | k) | (k | u))
      · rfl
      · rfl
      · rfl
      · cases k <;> rfl
      · rfl
    · cases a <;> cases b <;> first | rfl | exact False.elim (no ⟨.target .word,rfl⟩)
    · cases k with
      | coins => exact False.elim (no ⟨.target .coins, rfl⟩)
      | answers => exact False.elim (no ⟨.target .answers, rfl⟩)
      | coinWidth => exact False.elim (no ⟨.target .coinWidth, rfl⟩)
      | answerWidth => exact False.elim (no ⟨.target .calls, rfl⟩)
      | copies => exact False.elim (no ⟨.target .copies, rfl⟩)
      | _ => rfl
  · rfl
  · cases k' <;> rfl
  · cases e <;> rfl

private theorem outside_refute (G R : Generator) (x : Input) (yes mask witness : List Bool) (width : Nat)
    (j : Stack G R) (no : ¬ ∃ k, (copyPhase G R true).slot k = j) :
    filled G R x yes mask witness width true j = stage G R x yes mask witness width true j := by
  rcases j with ((k | (k | u)) | (e | u))
  · rcases k with (k | (k | u)) <;> rfl
  · refine (refute_entry G R x x x yes mask witness width k).trans
      (Eq.trans ?_ (refute_entry G R x x empty yes mask witness width k).symm)
    rcases k with ((((k | k) | u) | k) | (k | u))
    · by_cases eq : k = G.machine.k₀
      · subst k; exact False.elim (no ⟨.target .word, rfl⟩)
      exact (BitMachineCompose.init_else G.machine (SATClaimStepTM.wordCode G x.word) eq).trans
        (BitMachineCompose.init_else G.machine (SATClaimStepTM.wordCode G empty.word) eq).symm
    · rcases k with (k | u)
      · cases k <;> rfl
      · rfl
    · rfl
    · rcases k with (k | u)
      · cases k <;> rfl
      · rfl
    · cases k with
      | coins => exact False.elim (no ⟨.target .coins, rfl⟩)
      | answers => exact False.elim (no ⟨.target .answers, rfl⟩)
      | coinWidth => exact False.elim (no ⟨.target .coinWidth, rfl⟩)
      | calls => exact False.elim (no ⟨.target .calls, rfl⟩)
      | _ => rfl
    · rfl
  · rfl
  · rfl
  · exact False.elim (no ⟨.target .copies,rfl⟩)

theorem before_bank (G R : Generator) (x : Input) (yes mask witness : List Bool) (width : Nat) (second : Bool) :
    let t := stage G R x yes mask witness width second
    StackPhaseLink.place (copyPhase G R second) t (beforeCopy x).stk = t := by
  apply StackPhaseLink.place_agrees _ (copy_inj G R second)
  · intro k
    cases k with
    | source k => cases k <;> rfl
    | scratch k => rfl
    | target k =>
      unfold stage
      rw [address]
      cases second <;> cases k <;> rfl
  · exact fun _ _ => rfl

theorem after_bank (G R : Generator) (x : Input) (yes mask witness : List Bool) (width : Nat) (second : Bool) :
    StackPhaseLink.place (copyPhase G R second) (stage G R x yes mask witness width second) (afterCopy x).stk =
      filled G R x yes mask witness width second := by
  apply StackPhaseLink.place_agrees _ (copy_inj G R second)
  · intro k
    cases k with
    | source k => cases k <;> rfl
    | scratch k => rfl
    | target k =>
      unfold filled
      rw [address]
      cases second <;> rfl
  · cases second
    · exact outside_scan G R x yes mask witness width
    · exact outside_refute G R x yes mask witness width

end

end NPOracle.SATMatrixCopyTM
